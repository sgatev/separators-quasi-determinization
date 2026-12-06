// Matching throughput of the finite-state devices of the thesis.
//
// Every device is converted to dense arrays before matching, so that all of
// them pay one array access per table look-up. The NFA is simulated with bit
// sets of states. Each measurement matches a random word over the alphabet of
// the expression in full; the median of several runs is reported.
//
// For comparison, the same languages are matched with RE2, PCRE2 (with JIT if
// available) and Vectorscan (the ARM port of Hyperscan), using idiomatic
// patterns anchored at both ends.

#include <algorithm>
#include <array>
#include <chrono>
#include <cinttypes>
#include <cstdio>
#include <functional>
#include <iostream>
#include <optional>
#include <random>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "boundary_quasi_determinize.h"
#include "hs/hs.h"
#include "determinize.h"
#include "dfa.h"
#include "eager_quasi_determinize.h"
#include "nfa.h"
#include "owner_quasi_determinize.h"
#include "parser.h"
#include "pcre2.h"
#include "qdfa.h"
#include "re2/re2.h"
#include "regex.h"
#include "separator.h"
#include "thompson_description.h"
#include "thompson_nfa_builder.h"

namespace sqdfa {
namespace {

constexpr int kRuns = 7;
constexpr size_t kInputSize = 4 << 20;
constexpr size_t kCheckWords = 2000;

// Maps the symbols of the alphabet to 0, 1, ...
struct Alphabet {
  explicit Alphabet(const Nfa& nfa)
      : symbols(std::begin(nfa.alphabet), std::end(nfa.alphabet)) {
    std::sort(std::begin(symbols), std::end(symbols));
    index.fill(-1);
    for (size_t s = 0; s < symbols.size(); s++) {
      index[static_cast<unsigned char>(symbols[s])] = s;
    }
  }

  std::vector<char> symbols;
  std::array<int, 256> index;
};

// NFA simulation with bit sets: next[state][symbol] is the epsilon closure of
// the symbol successors of state.
class BitSetNfa {
 public:
  BitSetNfa(const Nfa& nfa, const Alphabet& alphabet)
      : alphabet_(alphabet),
        words_((nfa.StatesCount() + 63) / 64),
        start_(words_),
        final_(words_),
        next_(nfa.StatesCount() * alphabet.symbols.size() * words_) {
    std::vector<uint32_t> start = {nfa.start_state};
    nfa.EpsilonClosure(&start);
    for (uint32_t state : start) Set(start_.data(), state);
    Set(final_.data(), nfa.final_state);
    for (uint32_t state = 0; state < nfa.StatesCount(); state++) {
      for (size_t s = 0; s < alphabet.symbols.size(); s++) {
        std::vector<uint32_t> from = {state};
        std::vector<uint32_t> to;
        nfa.MakeTransitions(from, alphabet.symbols[s], &to);
        for (uint32_t target : to) Set(Row(state, s), target);
      }
    }
  }

  bool Match(std::string_view input) const { return Traverse<false>(input); }
  uint64_t CountMatchingPrefixes(std::string_view input) const {
    return Traverse<true>(input);
  }

 private:
  template <bool kCount>
  uint64_t Traverse(std::string_view input) const {
    std::vector<uint64_t> current = start_;
    std::vector<uint64_t> next(words_);
    uint64_t count = 0;
    for (char symbol : input) {
      const int s = alphabet_.index[static_cast<unsigned char>(symbol)];
      if (s < 0) return count;
      std::fill(std::begin(next), std::end(next), 0);
      for (size_t w = 0; w < words_; w++) {
        for (uint64_t bits = current[w]; bits != 0; bits &= bits - 1) {
          const uint32_t state = w * 64 + __builtin_ctzll(bits);
          const uint64_t* row = Row(state, s);
          for (size_t v = 0; v < words_; v++) next[v] |= row[v];
        }
      }
      std::swap(current, next);
      if constexpr (kCount) count += IsFinal(current);
    }
    return kCount ? count : IsFinal(current);
  }

  bool IsFinal(const std::vector<uint64_t>& current) const {
    for (size_t w = 0; w < words_; w++) {
      if (current[w] & final_[w]) return true;
    }
    return false;
  }

  static void Set(uint64_t* bits, uint32_t state) {
    bits[state / 64] |= uint64_t{1} << (state % 64);
  }
  uint64_t* Row(uint32_t state, size_t s) {
    return next_.data() + (state * alphabet_.symbols.size() + s) * words_;
  }
  const uint64_t* Row(uint32_t state, size_t s) const {
    return next_.data() + (state * alphabet_.symbols.size() + s) * words_;
  }

  const Alphabet& alphabet_;
  size_t words_;
  std::vector<uint64_t> start_;
  std::vector<uint64_t> final_;
  std::vector<uint64_t> next_;
};

// A DFA as a dense table. Missing transitions lead to a dead state.
class DenseDfa {
 public:
  DenseDfa(const Dfa& dfa, const Alphabet& alphabet)
      : alphabet_(alphabet), size_(alphabet.symbols.size()) {
    const uint32_t dead = dfa.StatesCount();
    next_.resize((dfa.StatesCount() + 1) * size_, dead);
    final_.resize(dfa.StatesCount() + 1, false);
    for (uint32_t state = 0; state < dfa.StatesCount(); state++) {
      final_[state] = dfa.IsFinal(state);
      for (size_t s = 0; s < size_; s++) {
        const uint32_t target = dfa.Next(state, alphabet.symbols[s]);
        if (target != uint32_null) next_[state * size_ + s] = target;
      }
    }
    start_ = dfa.StartState();
  }

  bool Match(std::string_view input) const { return Traverse<false>(input); }
  uint64_t CountMatchingPrefixes(std::string_view input) const {
    return Traverse<true>(input);
  }

 private:
  template <bool kCount>
  uint64_t Traverse(std::string_view input) const {
    uint32_t state = start_;
    uint64_t count = 0;
    for (char symbol : input) {
      const int s = alphabet_.index[static_cast<unsigned char>(symbol)];
      if (s < 0) return count;
      state = next_[state * size_ + s];
      if constexpr (kCount) count += final_[state];
    }
    return kCount ? count : final_[state];
  }

  const Alphabet& alphabet_;
  size_t size_;
  uint32_t start_;
  std::vector<uint32_t> next_;
  std::vector<bool> final_;
};

// A QDFA of Algorithm quasi_det_sfsa_components as dense tables, with the
// tabulated separator extension function eta_x.
template <int K>
class DenseQdfa {
 public:
  DenseQdfa(const Qdfa<K>& qdfa, const Alphabet& alphabet)
      : alphabet_(alphabet), size_(alphabet.symbols.size()) {
    separators_ = qdfa.state_etas_.size();
    eta_x_.resize(separators_ * separators_);
    for (uint32_t x = 0; x < separators_; x++) {
      for (uint32_t y = 0; y < separators_; y++) {
        eta_x_[x * separators_ + y] =
            FindTransitionTarget(qdfa.etas_, qdfa.state_etas_[x], y);
      }
    }
    for (int i = 0; i < K; i++) {
      const QdfaComponent& component = qdfa.components_[i];
      Component& dense = components_[i];
      const uint32_t states = component.StatesCount();
      dense.start = component.StartState();
      dense.tau.resize(states * size_);
      dense.rho.resize(states);
      dense.eta.resize(states * separators_);
      dense.final.resize(states);
      for (uint32_t state = 0; state < states; state++) {
        dense.final[state] = component.IsFinal(state);
        dense.rho[state] = component.MakeRhoTransition(state);
        for (size_t s = 0; s < size_; s++) {
          dense.tau[state * size_ + s] =
              component.MakeTauTransition(state, alphabet.symbols[s]);
        }
        for (uint32_t x = 0; x < separators_; x++) {
          dense.eta[state * separators_ + x] =
              component.MakeEtaTransition(state, x);
        }
      }
    }
  }

  bool Match(std::string_view input) const { return Traverse<false>(input); }
  uint64_t CountMatchingPrefixes(std::string_view input) const {
    return Traverse<true>(input);
  }

 private:
  template <bool kCount>
  uint64_t Traverse(std::string_view input) const {
    std::array<uint32_t, K> state;
    for (int i = 0; i < K; i++) state[i] = components_[i].start;
    uint64_t count = 0;
    for (char symbol : input) {
      const int s = alphabet_.index[static_cast<unsigned char>(symbol)];
      if (s < 0) return count;
      std::array<uint32_t, K> tau;
      for (int i = 0; i < K; i++) {
        tau[i] = components_[i].tau[state[i] * size_ + s];
      }
      uint32_t x = components_[0].rho[tau[0]];
      for (int i = 1; i < K; i++) {
        x = eta_x_[x * separators_ + components_[i].rho[tau[i]]];
      }
      for (int i = 0; i < K; i++) {
        state[i] = components_[i].eta[tau[i] * separators_ + x];
      }
      if constexpr (kCount) count += IsFinal(state);
    }
    return kCount ? count : IsFinal(state);
  }

  bool IsFinal(const std::array<uint32_t, K>& state) const {
    for (int i = 0; i < K; i++) {
      if (components_[i].final[state[i]]) return true;
    }
    return false;
  }

  struct Component {
    uint32_t start;
    std::vector<uint32_t> tau;
    std::vector<uint32_t> rho;
    std::vector<uint32_t> eta;
    std::vector<bool> final;
  };

  const Alphabet& alphabet_;
  size_t size_;
  uint32_t separators_;
  std::vector<uint32_t> eta_x_;
  std::array<Component, K> components_;
};

// RE2 with the given memory budget; RE2 falls back from its lazy DFA to an NFA
// simulation when the DFA states do not fit.
class Re2Matcher {
 public:
  Re2Matcher(const std::string& pattern, int64_t max_mem)
      : re_(pattern, Options(max_mem)) {}

  bool ok() const { return re_.ok(); }
  bool Match(std::string_view input) const {
    return RE2::FullMatch(input, re_);
  }

 private:
  static RE2::Options Options(int64_t max_mem) {
    RE2::Options options;
    options.set_max_mem(max_mem);
    options.set_log_errors(false);
    return options;
  }

  RE2 re_;
};

// PCRE2 anchored at both ends, JIT-compiled if PCRE2 supports it.
class Pcre2Matcher {
 public:
  explicit Pcre2Matcher(const std::string& pattern) {
    int error;
    PCRE2_SIZE offset;
    code_ = pcre2_compile(reinterpret_cast<PCRE2_SPTR>(pattern.data()),
                          pattern.size(), PCRE2_ANCHORED | PCRE2_ENDANCHORED,
                          &error, &offset, nullptr);
    if (code_ == nullptr) return;
    jit_ = pcre2_jit_compile(code_, PCRE2_JIT_COMPLETE) == 0;
    match_data_ = pcre2_match_data_create_from_pattern(code_, nullptr);
    context_ = pcre2_match_context_create(nullptr);
    jit_stack_ = pcre2_jit_stack_create(32 << 10, 64 << 20, nullptr);
    pcre2_jit_stack_assign(context_, nullptr, jit_stack_);
  }
  ~Pcre2Matcher() {
    pcre2_jit_stack_free(jit_stack_);
    pcre2_match_context_free(context_);
    pcre2_match_data_free(match_data_);
    pcre2_code_free(code_);
  }
  Pcre2Matcher(const Pcre2Matcher&) = delete;
  Pcre2Matcher& operator=(const Pcre2Matcher&) = delete;

  bool ok() const { return code_ != nullptr; }
  bool jit() const { return jit_; }
  bool Match(std::string_view input) const {
    return pcre2_match(code_, reinterpret_cast<PCRE2_SPTR>(input.data()),
                       input.size(), 0, 0, match_data_, context_) >= 0;
  }

 private:
  pcre2_code* code_ = nullptr;
  pcre2_match_data* match_data_ = nullptr;
  pcre2_match_context* context_ = nullptr;
  pcre2_jit_stack* jit_stack_ = nullptr;
  bool jit_ = false;
};

// Vectorscan in block mode. For membership, the pattern is anchored with ^ and
// $ and reported once. For prefixes, it is anchored with ^ only, and every end
// offset of a match is reported.
class HsMatcher {
 public:
  HsMatcher(const std::string& pattern, bool prefixes) {
    const std::string anchored =
        "^(?:" + pattern + ")" + (prefixes ? "" : "$");
    hs_compile_error_t* error = nullptr;
    if (hs_compile(anchored.c_str(), prefixes ? 0 : HS_FLAG_SINGLEMATCH,
                   HS_MODE_BLOCK, nullptr, &database_, &error) !=
        HS_SUCCESS) {
      hs_free_compile_error(error);
      database_ = nullptr;
      return;
    }
    hs_alloc_scratch(database_, &scratch_);
  }
  ~HsMatcher() {
    hs_free_scratch(scratch_);
    hs_free_database(database_);
  }
  HsMatcher(const HsMatcher&) = delete;
  HsMatcher& operator=(const HsMatcher&) = delete;

  bool ok() const { return database_ != nullptr && scratch_ != nullptr; }
  bool Match(std::string_view input) const {
    return CountMatchingPrefixes(input) != 0;
  }
  uint64_t CountMatchingPrefixes(std::string_view input) const {
    uint64_t count = 0;
    hs_scan(database_, input.data(), input.size(), 0, scratch_, OnMatch,
            &count);
    return count;
  }

 private:
  static int OnMatch(unsigned int, unsigned long long, unsigned long long,
                     unsigned int, void* context) {
    ++*static_cast<uint64_t*>(context);
    return 0;
  }

  hs_database_t* database_ = nullptr;
  hs_scratch_t* scratch_ = nullptr;
};

std::string RandomWord(const Alphabet& alphabet, size_t length,
                       std::mt19937_64& random) {
  std::uniform_int_distribution<size_t> pick(0, alphabet.symbols.size() - 1);
  std::string word(length, ' ');
  for (char& c : word) c = alphabet.symbols[pick(random)];
  return word;
}

using Matcher = std::function<uint64_t(std::string_view)>;

// Returns the median throughput in MB/s, or nullopt if the matcher disagrees
// with the reference on the check words or the input.
std::optional<double> Measure(const Matcher& match, const Matcher& reference,
                              const std::vector<std::string>& check_words,
                              const std::string& input,
                              uint64_t expected) {
  for (const std::string& word : check_words) {
    if (match(word) != reference(word)) return std::nullopt;
  }
  if (match(input) != expected) return std::nullopt;
  std::vector<double> rates;
  uint64_t sink = 0;
  for (int run = 0; run < kRuns; run++) {
    const auto begin = std::chrono::steady_clock::now();
    sink += match(input);
    const auto end = std::chrono::steady_clock::now();
    const double seconds = std::chrono::duration<double>(end - begin).count();
    rates.push_back(input.size() / seconds / 1e6);
  }
  if (sink != kRuns * expected) return std::nullopt;
  std::sort(std::begin(rates), std::end(rates));
  return rates[kRuns / 2];
}

void Report(const std::string& name, const std::string& size,
            const std::optional<double>& rate) {
  std::printf("  %-22s %12s  ", name.c_str(), size.c_str());
  if (rate) {
    std::printf("%10.1f MB/s\n", *rate);
  } else {
    std::printf("%10s\n", "MISMATCH");
  }
}

// What a device computes on a word: whether the whole word is accepted, or
// the number of nonempty prefixes that are accepted.
enum class Task { kMembership, kPrefixes };

// Wraps a device with Match and, if it supports the task, with
// CountMatchingPrefixes as a Matcher for task.
template <class Device>
Matcher MakeMatcher(const Device& device, Task task) {
  if constexpr (requires { device.CountMatchingPrefixes(std::string_view()); }) {
    if (task == Task::kPrefixes) {
      return [&device](std::string_view w) {
        return device.CountMatchingPrefixes(w);
      };
    }
  }
  return [&device](std::string_view w) -> uint64_t { return device.Match(w); };
}

// The check words, the input and the expected results for one task.
struct Workload {
  Task task;
  Matcher reference;
  const std::vector<std::string>& check_words;
  const std::string& input;
  uint64_t expected;
};

template <class Device>
void Run(const std::string& name, const std::string& size,
         const Device& device, const Workload& workload) {
  Report(name, size,
         Measure(MakeMatcher(device, workload.task), workload.reference,
                 workload.check_words, workload.input, workload.expected));
}

template <int K>
void RunQdfa(const Nfa& nfa, const ThompsonDescription& description,
             const Alphabet& alphabet, const Workload& workload) {
  const SeparatedStates<K> separated = SeparateStates<K>(description);
  Nfa closed = nfa;
  const Qdfa<K> qdfa = EagerQuasiDeterminize<K>(closed, separated);
  const DenseQdfa<K> dense(qdfa, alphabet);
  Run(std::to_string(K) + "-QDFA''", std::to_string(qdfa.StatesCount()), dense,
      workload);
}

template <int K>
void RunBoundaryQdfa(const Nfa& nfa, const ThompsonDescription& description,
                     const Workload& workload) {
  const SeparatedStates<K> separated = SeparateStates<K>(description);
  const BoundaryQdfa<K> qdfa = BoundaryQuasiDeterminize<K>(nfa, separated);
  Run(std::to_string(K) + "-QDFA^b", std::to_string(qdfa.StatesCount()), qdfa,
      workload);
}

template <int K>
void RunOwnerQdfa(const Nfa& nfa, const ThompsonDescription& description,
                  const Workload& workload) {
  const SeparatedStates<K> separated = SeparateStates<K>(description);
  const std::optional<BoundaryQdfa<K>> qdfa =
      OwnerQuasiDeterminize<K>(nfa, separated);
  Run(std::to_string(K) + "-QDFA^p", std::to_string(qdfa->StatesCount()),
      *qdfa, workload);
}

// RE2 and PCRE2 have no interface that reports every matching prefix in one
// pass, so they are measured for membership only.
void RunEngines(const std::string& pattern, const Workload& workload) {
  if (workload.task == Task::kMembership) {
    for (const auto& [name, max_mem] :
         {std::pair<std::string, int64_t>{"RE2", 8 << 20},
          std::pair<std::string, int64_t>{"RE2 (1 GiB)", int64_t{1} << 30}}) {
      const Re2Matcher re2(pattern, max_mem);
      if (re2.ok()) Run(name, "", re2, workload);
    }
    const Pcre2Matcher pcre2(pattern);
    if (pcre2.ok()) {
      Run(pcre2.jit() ? "PCRE2 (JIT)" : "PCRE2", "", pcre2, workload);
    }
  }
  const HsMatcher hs(pattern, workload.task == Task::kPrefixes);
  if (hs.ok()) Run("Vectorscan", "", hs, workload);
}

void Run(const std::string& expression, const std::string& pattern,
         bool with_dfa) {
  ThompsonNfaBuilder builder;
  const auto parse_error =
      Parser<uint32_t, ThompsonNfaBuilder>::Parse(expression, &builder);
  if (parse_error) {
    std::cout << "error: " << *parse_error << std::endl;
    return;
  }
  const auto [nfa, description] = builder.Build();
  const Alphabet alphabet(nfa);

  std::mt19937_64 random(42);
  std::vector<std::string> check_words;
  std::uniform_int_distribution<size_t> length(0, 40);
  for (size_t w = 0; w < kCheckWords; w++) {
    check_words.push_back(RandomWord(alphabet, length(random), random));
  }
  const std::string input = RandomWord(alphabet, kInputSize, random);

  std::cout << "expression: " << expression << std::endl
            << "pattern: " << pattern << " (" << nfa.StatesCount()
            << " NFA states, input " << (kInputSize >> 20) << " MiB)"
            << std::endl;
  const BitSetNfa nfa_matcher(nfa, alphabet);
  std::optional<Dfa> dfa;
  std::optional<DenseDfa> dense_dfa;
  if (with_dfa) {
    dfa = Determinize(nfa);
    dense_dfa.emplace(*dfa, alphabet);
  }

  for (Task task : {Task::kMembership, Task::kPrefixes}) {
    const Matcher reference = MakeMatcher(nfa_matcher, task);
    const Workload workload = {task, reference, check_words, input,
                               reference(input)};
    std::printf("  %-22s %12s  %15s\n",
                task == Task::kMembership ? "membership" : "all prefixes",
                "states", "throughput");
    Run("NFA (bit sets)", std::to_string(nfa.StatesCount()), nfa_matcher,
        workload);
    if (dense_dfa) {
      Run("DFA", std::to_string(dfa->StatesCount()), *dense_dfa, workload);
    }
    RunQdfa<2>(nfa, description, alphabet, workload);
    RunQdfa<3>(nfa, description, alphabet, workload);
    RunBoundaryQdfa<2>(nfa, description, workload);
    RunBoundaryQdfa<4>(nfa, description, workload);
    RunBoundaryQdfa<8>(nfa, description, workload);
    RunBoundaryQdfa<16>(nfa, description, workload);
    RunOwnerQdfa<2>(nfa, description, workload);
    RunOwnerQdfa<4>(nfa, description, workload);
    RunOwnerQdfa<8>(nfa, description, workload);
    RunOwnerQdfa<16>(nfa, description, workload);
    RunEngines(pattern, workload);
  }
  std::cout << std::endl;
}

Union BinaryUnion() { return Union(Char('0'), Char('1')); }

Union LatinAlphabetUnion() {
  return Union({
      Char('a'), Char('b'), Char('c'), Char('d'), Char('e'), Char('f'),
      Char('g'), Char('h'), Char('i'), Char('j'), Char('k'), Char('l'),
      Char('m'), Char('n'), Char('o'), Char('p'), Char('q'), Char('r'),
      Char('s'), Char('t'), Char('u'), Char('v'), Char('w'), Char('x'),
      Char('y'), Char('z'),
  });
}

// The expressions are built as in main.cc, so that the devices are the same
// as in the thesis' tables.
std::string BinaryTail(int n) {
  Regex regex = Concat(Iter(BinaryUnion()), Char('0'), Times(BinaryUnion(), n));
  return RegexToString(&regex);
}

std::string Latin() {
  Regex regex = Concat(LatinAlphabetUnion(), Iter(LatinAlphabetUnion()));
  return RegexToString(&regex);
}

}  // namespace
}  // namespace sqdfa

int main() {
  char pcre2_version[64] = "";
  pcre2_config(PCRE2_CONFIG_VERSION, pcre2_version);
  std::cout << "Vectorscan/Hyperscan " << hs_version() << ", PCRE2 "
            << pcre2_version << ", RE2 from the Bazel Central Registry"
            << std::endl
            << std::endl;
  sqdfa::Run(sqdfa::BinaryTail(16), "[01]*0[01]{16}", true);
  sqdfa::Run(sqdfa::BinaryTail(20), "[01]*0[01]{20}", true);
  sqdfa::Run(sqdfa::BinaryTail(24), "[01]*0[01]{24}", false);
  sqdfa::Run(sqdfa::Latin(), "[a-z][a-z]*", true);
  return 0;
}
