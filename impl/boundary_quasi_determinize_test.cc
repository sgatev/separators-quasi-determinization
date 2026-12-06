#include "boundary_quasi_determinize.h"

#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "gtest/gtest.h"
#include "nfa.h"
#include "separator.h"
#include "test_util.h"

namespace sqdfa {
namespace {

template <int K>
std::pair<Nfa, BoundaryQdfa<K>> Build(
    std::string_view expression,
    SeparatorWeight weight = SeparatorWeight::kSymbols,
    bool pack_steps = true) {
  auto [nfa, description] = BuildThompsonNfa(expression);
  const SeparatedStates<K> separated_states =
      SeparateStates<K>(description, weight);
  return {nfa, BoundaryQuasiDeterminize<K>(nfa, separated_states,
                                           /*iterations=*/nullptr, pack_steps)};
}

TEST(BoundaryQuasiDeterminize, Example) {
  const auto [nfa, qdfa] = Build<2>("(0|1)*.0.(0|1)");
  EXPECT_FALSE(qdfa.Match(""));
  EXPECT_FALSE(qdfa.Match("0"));
  EXPECT_FALSE(qdfa.Match("10"));
  EXPECT_TRUE(qdfa.Match("101"));
  EXPECT_TRUE(qdfa.Match("0101101"));
  EXPECT_FALSE(qdfa.Match("10111"));
}

TEST(BoundaryQuasiDeterminize, BoundariesCoverSeparator) {
  auto [nfa, description] = BuildThompsonNfa("(0|1)*.0.(0|1).(0|1).(0|1)");
  const SeparatedStates<4> separated_states = SeparateStates<4>(description);
  const auto boundaries = ComputeBoundaries<4>(nfa, separated_states);
  for (uint32_t x : separated_states.separator) {
    bool covered = false;
    for (const auto& boundary : boundaries) {
      covered = covered || std::binary_search(std::begin(boundary),
                                              std::end(boundary), x);
    }
    EXPECT_TRUE(covered) << x;
  }
}

// The answers of the NFA of an expression: membership of the words over {0, 1}
// of length at most 10, and the number of accepted nonempty prefixes of the
// words over {0, 1, 2} of length at most 6. 2 is outside the alphabet, so no
// prefix that contains it is accepted. They are computed once per expression,
// since Nfa::Match is slow without optimization.
struct Reference {
  std::vector<std::string> words;
  std::vector<bool> accepted;
  std::vector<std::string> count_words;
  std::vector<uint64_t> counts;
};

const Reference& ReferenceFor(const std::string& expression) {
  static auto* cache = new std::map<std::string, Reference>;
  auto [it, inserted] = cache->try_emplace(expression);
  Reference& reference = it->second;
  if (inserted) {
    const Nfa nfa = BuildThompsonNfa(expression).first;
    reference.words = AllWords("01", 10);
    for (const std::string& word : reference.words) {
      reference.accepted.push_back(nfa.Match(word));
    }
    // AllWords lists every prefix of a word before the word.
    reference.count_words = AllWords("012", 6);
    std::map<std::string, uint64_t> counts = {{"", 0}};
    for (const std::string& word : reference.count_words) {
      if (!word.empty()) {
        counts[word] = counts.at(word.substr(0, word.size() - 1)) +
                       nfa.Match(word);
      }
      reference.counts.push_back(counts.at(word));
    }
  }
  return reference;
}

// Checks the device on random expressions, with the matching table packed
// into 64 bits, which fits for all test expressions, or with the fallback.
template <int K>
void ExpectAgreesWithNfa(SeparatorWeight weight, bool pack_steps,
                         int expressions) {
  for (const std::string& expression : RandomTestExpressions(expressions)) {
    const Reference& reference = ReferenceFor(expression);
    const BoundaryQdfa<K> qdfa = Build<K>(expression, weight, pack_steps).second;
    EXPECT_EQ(qdfa.packed_, pack_steps) << expression;
    const std::string context =
        std::to_string(K) + " components, weight " +
        std::to_string(static_cast<int>(weight)) + ", expression \"" +
        expression + "\"";
    for (size_t w = 0; w < reference.words.size(); w++) {
      EXPECT_EQ(qdfa.Match(reference.words[w]), reference.accepted[w])
          << context << ", word \"" << reference.words[w] << "\"";
    }
    for (size_t w = 0; w < reference.count_words.size(); w++) {
      EXPECT_EQ(qdfa.CountMatchingPrefixes(reference.count_words[w]),
                reference.counts[w])
          << context << ", word \"" << reference.count_words[w] << "\"";
    }
  }
}

TEST(BoundaryQuasiDeterminize, AgreesWithNfa) {
  for (SeparatorWeight weight :
       {SeparatorWeight::kStates, SeparatorWeight::kSymbols}) {
    ExpectAgreesWithNfa<2>(weight, /*pack_steps=*/true, 40);
    ExpectAgreesWithNfa<3>(weight, /*pack_steps=*/true, 40);
    ExpectAgreesWithNfa<4>(weight, /*pack_steps=*/true, 40);
    ExpectAgreesWithNfa<6>(weight, /*pack_steps=*/true, 40);
    ExpectAgreesWithNfa<8>(weight, /*pack_steps=*/true, 40);
  }
}

TEST(BoundaryQuasiDeterminize, UnpackedAgreesWithNfa) {
  for (SeparatorWeight weight :
       {SeparatorWeight::kStates, SeparatorWeight::kSymbols}) {
    ExpectAgreesWithNfa<2>(weight, /*pack_steps=*/false, 10);
    ExpectAgreesWithNfa<4>(weight, /*pack_steps=*/false, 10);
    ExpectAgreesWithNfa<8>(weight, /*pack_steps=*/false, 10);
  }
}

}  // namespace
}  // namespace sqdfa
