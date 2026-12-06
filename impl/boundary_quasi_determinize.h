#ifndef SQDFA_BOUNDARY_QUASI_DETERMINIZE_H_
#define SQDFA_BOUNDARY_QUASI_DETERMINIZE_H_

#include <algorithm>
#include <array>
#include <cassert>
#include <cinttypes>
#include <iterator>
#include <stack>
#include <string_view>
#include <vector>

#include "absl/algorithm/container.h"
#include "absl/base/attributes.h"
#include "absl/container/flat_hash_map.h"
#include "absl/container/flat_hash_set.h"
#include "composite_state.h"
#include "nfa.h"
#include "separator.h"

namespace sqdfa {

// The boundaries X_1, ..., X_K of a separation: X_i contains the separator
// states that share a transition with a state of Q_i. Separator states that
// share no transition with any Q_i are added to X_1, so that the boundaries
// cover X.
template <int K>
ABSL_MUST_USE_RESULT std::array<std::vector<uint32_t>, K> ComputeBoundaries(
    const Nfa& nfa, const SeparatedStates<K>& separated_states) {
  constexpr uint32_t kSeparator = uint32_null;
  std::vector<uint32_t> component_of(nfa.StatesCount(), kSeparator);
  for (int i = 0; i < K; i++) {
    for (uint32_t state : separated_states.components[i]) {
      if (!std::binary_search(std::begin(separated_states.separator),
                              std::end(separated_states.separator), state)) {
        component_of[state] = i;
      }
    }
  }

  std::array<std::vector<uint32_t>, K> boundaries;
  std::vector<bool> covered(nfa.StatesCount(), false);
  auto add = [&](uint32_t component, uint32_t separator_state) {
    boundaries[component].push_back(separator_state);
    covered[separator_state] = true;
  };
  for (uint32_t from = 0; from < nfa.StatesCount(); from++) {
    for (uint32_t tidx = nfa.state_transitions_[from]; tidx != uint32_null;
         tidx = nfa.transitions_[tidx].next) {
      const uint32_t to = nfa.transitions_[tidx].target;
      if (component_of[from] != kSeparator && component_of[to] == kSeparator) {
        add(component_of[from], to);
      }
      if (component_of[to] != kSeparator && component_of[from] == kSeparator) {
        add(component_of[to], from);
      }
    }
  }
  for (uint32_t state : separated_states.separator) {
    if (!covered[state]) {
      add(0, state);
    }
  }
  for (std::vector<uint32_t>& boundary : boundaries) {
    std::sort(std::begin(boundary), std::end(boundary));
    boundary.erase(std::unique(std::begin(boundary), std::end(boundary)),
                   std::end(boundary));
  }
  return boundaries;
}

// A quasi-deterministic finite-state automaton whose components are indexed
// by their boundaries. A separator state is a bit mask with a field of |X_i|
// bits for every component i, so that the i-th component reads the states of
// X_i with one shift and one mask. A state of X that belongs to several
// boundaries has a bit in each of their fields.
template <int K>
class BoundaryQdfa {
 public:
  struct TauEntry {
    // The row of the eta table of tau(P, sigma) restricted to Q_i u X_i.
    uint32_t row;
    // rho(tau(P, sigma)): the separator states reached, in the fields of
    // all boundaries that contain them.
    uint64_t rho;
  };

  // An entry of the matching table: tau(eta(row, mask), sigma), with the
  // finality of eta(row, mask).
  struct Step {
    // The row of the eta table of the value of tau, shifted by |X_i|.
    uint32_t row_position;
    // Whether eta(row, mask) is final.
    uint32_t final;
    // rho of the value of tau, as in TauEntry.
    uint64_t rho;
  };

  struct Component {
    // |X_i|, and the position of the field of X_i in the separator state.
    // The field of an empty boundary is at position 0.
    int boundary_size = 0;
    int field_offset = 0;
    uint32_t start_state;
    // tau[state * alphabet_size + symbol_index].
    std::vector<TauEntry> tau;
    std::vector<bool> final_states;
    // eta[row << |X_i| | compressed mask].
    std::vector<uint32_t> eta;
    // The matching table, which folds eta into tau so that a symbol costs one
    // dependent look-up: steps[sigma * positions + (row << |X_i| | mask)] is
    // the step from eta(row, mask) on sigma. Position eta.size() stands for
    // the start state. final_positions[position] is the finality of its state.
    // If the steps fit into 64 bits, they are stored in packed_steps instead
    // of steps, as rho | final << W | row_position << (W + 1) for W the total
    // size of the boundaries.
    uint32_t positions = 0;
    uint32_t start_position = 0;
    std::vector<Step> steps;
    std::vector<uint64_t> packed_steps;
    std::vector<bool> final_positions;
    // Number of distinct quasi-states (explored states and tau results).
    uint32_t quasi_states_count = 0;
    // Number of entries of tau with nonempty values.
    uint32_t nonempty_tau_count = 0;

    // The bits of the states of X_i in the separator state: bit b is set if
    // the b-th state of X_i was reached.
    uint32_t Compress(uint64_t separator) const {
      return static_cast<uint32_t>(separator >> field_offset) &
             ((uint32_t{1} << boundary_size) - 1);
    }
  };

  bool Match(const std::string_view input) const {
    return Traverse</*kCount=*/false>(input) != 0;
  }

  // The number of nonempty prefixes of input in the language.
  uint64_t CountMatchingPrefixes(const std::string_view input) const {
    return Traverse</*kCount=*/true>(input);
  }

  uint32_t StatesCount() const {
    uint32_t result = 0;
    for (const Component& component : components_) {
      result += component.quasi_states_count;
    }
    return result;
  }

  // Entries of tau with nonempty values plus entries of eta, as for Qdfa.
  uint32_t TransitionsCount() const {
    uint32_t result = 0;
    for (const Component& component : components_) {
      result += component.nonempty_tau_count + component.eta.size();
    }
    return result;
  }

  // Returns whether input is accepted, or with kCount the number of nonempty
  // prefixes of input that are accepted. A step reads the finality of the
  // state it leaves, so the count lags by one symbol and is corrected at the
  // end.
  template <bool kCount>
  uint64_t Traverse(const std::string_view input) const {
    return packed_ ? Traverse<kCount, /*kPacked=*/true>(input)
                   : Traverse<kCount, /*kPacked=*/false>(input);
  }

  template <bool kCount, bool kPacked>
  uint64_t Traverse(const std::string_view input) const {
    std::array<uint32_t, K> position;
    for (int i = 0; i < K; i++) {
      position[i] = components_[i].start_position;
    }
    uint64_t count = 0;
    for (char symbol : input) {
      const int symbol_index = symbol_index_[static_cast<unsigned char>(symbol)];
      if (symbol_index < 0) {
        if constexpr (!kCount) {
          return 0;
        }
        break;
      }
      std::array<uint32_t, K> row_position;
      uint64_t separator = 0;
      uint32_t final = 0;
      for (int i = 0; i < K; i++) {
        const Component& component = components_[i];
        const size_t index =
            static_cast<size_t>(symbol_index) * component.positions +
            position[i];
        if constexpr (kPacked) {
          // The bits above the fields of the boundaries do not disturb
          // Compress, which reads only the field of its component.
          const uint64_t step = component.packed_steps[index];
          row_position[i] = step >> (boundaries_size_ + 1);
          separator |= step;
        } else {
          const Step& step = component.steps[index];
          row_position[i] = step.row_position;
          separator |= step.rho;
          final |= step.final;
        }
      }
      if constexpr (kPacked) {
        final = separator >> boundaries_size_ & 1;
      }
      for (int i = 0; i < K; i++) {
        position[i] = row_position[i] | components_[i].Compress(separator);
      }
      if constexpr (kCount) {
        count += final;
      }
    }
    if constexpr (!kCount) {
      return IsFinal(position);
    }
    // No step leads to the start position, so it remains only if no symbol
    // was read.
    if (position[0] == components_[0].start_position) {
      return 0;
    }
    // The first step counted the start state, and the last state is not yet
    // counted.
    std::array<uint32_t, K> start;
    for (int i = 0; i < K; i++) {
      start[i] = components_[i].start_position;
    }
    return count - IsFinal(start) + IsFinal(position);
  }

  bool IsFinal(const std::array<uint32_t, K>& position) const {
    for (int i = 0; i < K; i++) {
      if (components_[i].final_positions[position[i]]) {
        return true;
      }
    }
    return false;
  }

  std::array<Component, K> components_;
  // W, the total size of the boundaries, and whether the steps are packed.
  int boundaries_size_ = 0;
  bool packed_ = false;
  std::array<int, 256> symbol_index_;
  uint32_t alphabet_size_ = 0;
};

// The number of distinct quasi-states of each component that occur in global
// states reachable from the start state, |R_i| = |{delta*(s, w)^i}|, found by
// a traversal of the reachable global states.
template <int K>
ABSL_MUST_USE_RESULT std::array<uint64_t, K> ReachableQuasiStatesCount(
    const BoundaryQdfa<K>& qdfa) {
  using GlobalState = std::array<uint32_t, K>;
  absl::flat_hash_set<GlobalState> visited;
  std::vector<GlobalState> pending;
  GlobalState start;
  for (int i = 0; i < K; i++) {
    start[i] = qdfa.components_[i].start_state;
  }
  visited.insert(start);
  pending.push_back(start);
  std::array<absl::flat_hash_set<uint32_t>, K> reachable;
  while (!pending.empty()) {
    const GlobalState state = pending.back();
    pending.pop_back();
    for (int i = 0; i < K; i++) {
      reachable[i].insert(state[i]);
    }
    for (uint32_t symbol = 0; symbol < qdfa.alphabet_size_; symbol++) {
      std::array<typename BoundaryQdfa<K>::TauEntry, K> tau;
      uint64_t separator = 0;
      for (int i = 0; i < K; i++) {
        tau[i] = qdfa.components_[i]
                     .tau[state[i] * qdfa.alphabet_size_ + symbol];
        separator |= tau[i].rho;
      }
      GlobalState next;
      for (int i = 0; i < K; i++) {
        const auto& component = qdfa.components_[i];
        next[i] = component.eta[(static_cast<size_t>(tau[i].row)
                                 << component.boundary_size) |
                                component.Compress(separator)];
      }
      if (visited.insert(next).second) {
        pending.push_back(next);
      }
    }
  }
  std::array<uint64_t, K> result;
  for (int i = 0; i < K; i++) {
    result[i] = reachable[i].size();
  }
  return result;
}

// Per-component quasi-determinization in which the quasi-states of component i
// are the restrictions Reach(w) n parts[i], and eta_i is tabulated for the
// 2^|X_i| subsets of the boundary X_i only. The parts and boundaries must
// satisfy the conditions of BoundaryQuasiDeterminize or of
// OwnerQuasiDeterminize. Counts the explored quasi-states in iterations. The
// steps of the matching table are packed into 64 bits if they fit and
// pack_steps is true.
template <int K>
ABSL_MUST_USE_RESULT BoundaryQdfa<K> QuasiDeterminizeParts(
    const Nfa& nfa, const std::vector<uint32_t>& separator,
    const std::array<std::vector<uint32_t>, K>& boundaries,
    const std::array<std::vector<uint32_t>, K>& parts,
    uint64_t* iterations = nullptr, bool pack_steps = true) {
  assert(separator.size() <= 64);

  BoundaryQdfa<K> qdfa;
  std::vector<char> alphabet(std::begin(nfa.alphabet), std::end(nfa.alphabet));
  std::sort(std::begin(alphabet), std::end(alphabet));
  qdfa.alphabet_size_ = alphabet.size();
  qdfa.symbol_index_.fill(-1);
  for (size_t s = 0; s < alphabet.size(); s++) {
    qdfa.symbol_index_[static_cast<unsigned char>(alphabet[s])] = s;
  }

  auto separator_bit = [&](uint32_t state) {
    return std::lower_bound(std::begin(separator), std::end(separator),
                            state) -
           std::begin(separator);
  };
  // The fields of the boundaries in the separator state, and for every state
  // of X its bits in them.
  std::vector<uint64_t> separator_fields(separator.size(), 0);
  int field_offset = 0;
  for (int i = 0; i < K; i++) {
    const std::vector<uint32_t>& boundary = boundaries[i];
    qdfa.components_[i].boundary_size = boundary.size();
    qdfa.components_[i].field_offset = boundary.empty() ? 0 : field_offset;
    for (size_t b = 0; b < boundary.size(); b++) {
      separator_fields[separator_bit(boundary[b])] |= uint64_t{1}
                                                      << (field_offset + b);
    }
    field_offset += boundary.size();
  }
  assert(field_offset <= 64);
  qdfa.boundaries_size_ = field_offset;
  auto separator_mask = [&](const std::vector<uint32_t>& states) {
    uint64_t mask = 0;
    for (uint32_t state : states) {
      if (std::binary_search(std::begin(separator), std::end(separator),
                             state)) {
        mask |= separator_fields[separator_bit(state)];
      }
    }
    return mask;
  };

  std::vector<uint32_t> start_closure = {nfa.start_state};
  nfa.EpsilonClosure(&start_closure);
  std::sort(std::begin(start_closure), std::end(start_closure));

  for (int i = 0; i < K; i++) {
    typename BoundaryQdfa<K>::Component& component = qdfa.components_[i];
    const std::vector<uint32_t>& boundary = boundaries[i];

    const std::vector<uint32_t>& part = parts[i];
    auto restrict = [&](const std::vector<uint32_t>& states) {
      std::vector<uint32_t> result;
      absl::c_set_intersection(states, part, std::back_inserter(result));
      return CompositeState(result);
    };

    // The closures Delta_eps(E) n parts[i] for E a subset of X_i.
    const uint32_t subsets = uint32_t{1} << boundary.size();
    std::vector<std::vector<uint32_t>> boundary_closures(subsets);
    for (uint32_t e = 0; e < subsets; e++) {
      std::vector<uint32_t> states;
      for (size_t b = 0; b < boundary.size(); b++) {
        if (e >> b & 1) {
          states.push_back(boundary[b]);
        }
      }
      nfa.EpsilonClosure(&states);
      std::sort(std::begin(states), std::end(states));
      CompositeState restricted = restrict(states);
      boundary_closures[e].assign(std::begin(restricted), std::end(restricted));
    }

    // Ids of the explored quasi-states (U_i), and of the distinct values of
    // tau restricted to parts[i] (the rows of eta).
    absl::flat_hash_map<CompositeState, uint32_t> explored;
    absl::flat_hash_map<CompositeState, uint32_t> rows;
    absl::flat_hash_map<CompositeState, bool> quasi_states;
    std::vector<CompositeState> pending;

    auto explore = [&](const CompositeState& state) {
      quasi_states[state] = true;
      auto [it, inserted] = explored.try_emplace(state, explored.size());
      if (inserted) {
        pending.push_back(state);
      }
      return it->second;
    };

    component.start_state = explore(restrict(start_closure));
    // States are explored in order of their ids, so that tau and final_states
    // can be indexed by them.
    for (size_t next = 0; next < pending.size(); next++) {
      const CompositeState state = pending[next];
      if (iterations != nullptr) {
        ++*iterations;
      }
      component.final_states.push_back(std::binary_search(
          std::begin(state), std::end(state), nfa.final_state));

      for (char symbol : alphabet) {
        std::vector<uint32_t> next_states;
        nfa.MakeTransitions(state, symbol, &next_states);
        const CompositeState tau = restrict(next_states);
        if (!tau.empty()) {
          component.nonempty_tau_count++;
        }
        quasi_states[tau] = true;

        auto [row_it, new_row] = rows.try_emplace(tau, rows.size());
        if (new_row) {
          component.eta.resize(component.eta.size() + subsets);
          for (uint32_t e = 0; e < subsets; e++) {
            std::vector<uint32_t> eta;
            absl::c_set_union(tau, boundary_closures[e],
                              std::back_inserter(eta));
            // explore may reallocate pending but not eta.
            const uint32_t eta_id = explore(CompositeState(eta));
            component.eta[(static_cast<size_t>(row_it->second)
                           << boundary.size()) |
                          e] = eta_id;
          }
        }
        component.tau.push_back(
            {row_it->second, separator_mask(next_states)});
      }
    }
    component.quasi_states_count = quasi_states.size();

    // The matching table.
    const uint32_t alphabet_size = qdfa.alphabet_size_;
    component.positions = component.eta.size() + 1;
    component.start_position = component.eta.size();
    component.steps.resize(static_cast<size_t>(alphabet_size) *
                           component.positions);
    component.final_positions.resize(component.positions);
    auto fill = [&](uint32_t position, uint32_t state) {
      const bool final = component.final_states[state];
      component.final_positions[position] = final;
      for (uint32_t s = 0; s < alphabet_size; s++) {
        const typename BoundaryQdfa<K>::TauEntry& tau =
            component.tau[state * alphabet_size + s];
        assert((static_cast<uint64_t>(tau.row) << boundary.size()) <
               uint32_null);
        component.steps[static_cast<size_t>(s) * component.positions +
                        position] = {tau.row << boundary.size(), final,
                                     tau.rho};
      }
    };
    for (uint32_t position = 0; position < component.eta.size(); position++) {
      fill(position, component.eta[position]);
    }
    fill(component.start_position, component.start_state);
  }

  // Pack the steps if the row positions fit above the fields and the bit of
  // finality.
  const int row_shift = qdfa.boundaries_size_ + 1;
  bool fits = pack_steps && row_shift < 64;
  for (const auto& component : qdfa.components_) {
    fits = fits &&
           uint64_t{component.positions - 1} >> (64 - row_shift) == 0;
  }
  if (fits) {
    qdfa.packed_ = true;
    for (auto& component : qdfa.components_) {
      component.packed_steps.reserve(component.steps.size());
      for (const auto& step : component.steps) {
        component.packed_steps.push_back(
            step.rho | uint64_t{step.final} << qdfa.boundaries_size_ |
            uint64_t{step.row_position} << row_shift);
      }
      component.steps = {};
    }
  }
  return qdfa;
}

// The states of Q_i, sorted.
template <int K>
ABSL_MUST_USE_RESULT std::vector<uint32_t> ComponentInterior(
    const SeparatedStates<K>& separated_states, int i) {
  std::vector<uint32_t> interior;
  for (uint32_t state : separated_states.components[i]) {
    if (!std::binary_search(std::begin(separated_states.separator),
                            std::end(separated_states.separator), state)) {
      interior.push_back(state);
    }
  }
  std::sort(std::begin(interior), std::end(interior));
  return interior;
}

// Per-component quasi-determinization with boundaries: the quasi-states of
// component i are subsets of the bag Q_i u X_i, and eta_i is tabulated for the
// 2^|X_i| subsets of X_i only. Counts the explored quasi-states in iterations.
// With pack_steps false, the steps are never packed (for tests).
template <int K>
ABSL_MUST_USE_RESULT BoundaryQdfa<K> BoundaryQuasiDeterminize(
    const Nfa& nfa, const SeparatedStates<K>& separated_states,
    uint64_t* iterations = nullptr, bool pack_steps = true) {
  const std::array<std::vector<uint32_t>, K> boundaries =
      ComputeBoundaries<K>(nfa, separated_states);
  std::array<std::vector<uint32_t>, K> bags;
  for (int i = 0; i < K; i++) {
    bags[i] = ComponentInterior<K>(separated_states, i);
    bags[i].insert(std::end(bags[i]), std::begin(boundaries[i]),
                   std::end(boundaries[i]));
    std::sort(std::begin(bags[i]), std::end(bags[i]));
  }
  return QuasiDeterminizeParts<K>(nfa, separated_states.separator, boundaries,
                                  bags, iterations, pack_steps);
}

}  // namespace sqdfa

#endif  // SQDFA_BOUNDARY_QUASI_DETERMINIZE_H_
