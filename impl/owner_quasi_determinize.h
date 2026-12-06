#ifndef SQDFA_OWNER_QUASI_DETERMINIZE_H_
#define SQDFA_OWNER_QUASI_DETERMINIZE_H_

#include <algorithm>
#include <array>
#include <cinttypes>
#include <iterator>
#include <optional>
#include <vector>

#include "absl/base/attributes.h"
#include "boundary_quasi_determinize.h"
#include "nfa.h"
#include "separator.h"
#include "types.h"

namespace sqdfa {

// The states that matter for the future of a set of reached states: those with
// a transition labelled with a symbol, and the final state.
ABSL_MUST_USE_RESULT inline std::vector<bool> ActiveStates(const Nfa& nfa) {
  std::vector<bool> active(nfa.StatesCount(), false);
  for (uint32_t from = 0; from < nfa.StatesCount(); from++) {
    for (uint32_t tidx = nfa.state_transitions_[from]; tidx != uint32_null;
         tidx = nfa.transitions_[tidx].next) {
      if (nfa.transitions_[tidx].value != char_empty) {
        active[from] = true;
      }
    }
  }
  active[nfa.final_state] = true;
  return active;
}

// An ownership of the active separator states: every active state x of X is
// assigned to one component j with x in X_j such that all symbol transitions
// of x lead into Q_j u X. Returns nullopt if some separator state has symbol
// transitions into two different components.
template <int K>
ABSL_MUST_USE_RESULT std::optional<std::array<std::vector<uint32_t>, K>>
ComputeOwnedParts(const Nfa& nfa, const SeparatedStates<K>& separated_states,
                  const std::array<std::vector<uint32_t>, K>& boundaries) {
  constexpr int kNone = -1;
  std::vector<int> component_of(nfa.StatesCount(), kNone);
  std::array<std::vector<uint32_t>, K> interiors;
  for (int i = 0; i < K; i++) {
    interiors[i] = ComponentInterior<K>(separated_states, i);
    for (uint32_t state : interiors[i]) {
      component_of[state] = i;
    }
  }
  const std::vector<bool> active = ActiveStates(nfa);

  std::array<std::vector<uint32_t>, K> parts;
  for (int i = 0; i < K; i++) {
    for (uint32_t state : interiors[i]) {
      if (active[state]) {
        parts[i].push_back(state);
      }
    }
  }
  for (uint32_t x : separated_states.separator) {
    if (!active[x]) {
      continue;
    }
    int owner = kNone;
    for (uint32_t tidx = nfa.state_transitions_[x]; tidx != uint32_null;
         tidx = nfa.transitions_[tidx].next) {
      if (nfa.transitions_[tidx].value == char_empty) {
        continue;
      }
      const int target = component_of[nfa.transitions_[tidx].target];
      if (target == kNone) {
        continue;
      }
      if (owner != kNone && owner != target) {
        return std::nullopt;
      }
      owner = target;
    }
    if (owner == kNone) {
      for (int i = 0; i < K && owner == kNone; i++) {
        if (std::binary_search(std::begin(boundaries[i]),
                               std::end(boundaries[i]), x)) {
          owner = i;
        }
      }
    }
    parts[owner].push_back(x);
  }
  for (std::vector<uint32_t>& part : parts) {
    std::sort(std::begin(part), std::end(part));
  }
  return parts;
}

// Per-component quasi-determinization with owners: every active state belongs
// to the quasi-states of exactly one component, so the exponents of the bounds
// 2^|O_i| sum to the number of active states. The separator state passed
// between the components is the set of separator states reached in the step,
// as for BoundaryQuasiDeterminize. Returns nullopt if no ownership exists.
template <int K>
ABSL_MUST_USE_RESULT std::optional<BoundaryQdfa<K>> OwnerQuasiDeterminize(
    const Nfa& nfa, const SeparatedStates<K>& separated_states,
    uint64_t* iterations = nullptr) {
  const std::array<std::vector<uint32_t>, K> boundaries =
      ComputeBoundaries<K>(nfa, separated_states);
  const std::optional<std::array<std::vector<uint32_t>, K>> parts =
      ComputeOwnedParts<K>(nfa, separated_states, boundaries);
  if (!parts) {
    return std::nullopt;
  }
  return QuasiDeterminizeParts<K>(nfa, separated_states.separator, boundaries,
                                  *parts, iterations);
}

}  // namespace sqdfa

#endif  // SQDFA_OWNER_QUASI_DETERMINIZE_H_
