#include "owner_quasi_determinize.h"

#include <optional>
#include <string>
#include <string_view>
#include <utility>

#include "boundary_quasi_determinize.h"
#include "gtest/gtest.h"
#include "nfa.h"
#include "separator.h"
#include "test_util.h"

namespace sqdfa {
namespace {

template <int K>
std::pair<Nfa, std::optional<BoundaryQdfa<K>>> Build(
    std::string_view expression,
    SeparatorWeight weight = SeparatorWeight::kSymbols) {
  auto [nfa, description] = BuildThompsonNfa(expression);
  const SeparatedStates<K> separated_states =
      SeparateStates<K>(description, weight);
  return {nfa, OwnerQuasiDeterminize<K>(nfa, separated_states)};
}

TEST(OwnerQuasiDeterminize, Example) {
  const auto [nfa, qdfa] = Build<2>("(0|1)*.0.(0|1)");
  ASSERT_TRUE(qdfa.has_value());
  EXPECT_FALSE(qdfa->Match(""));
  EXPECT_FALSE(qdfa->Match("0"));
  EXPECT_FALSE(qdfa->Match("10"));
  EXPECT_TRUE(qdfa->Match("101"));
  EXPECT_TRUE(qdfa->Match("0101101"));
  EXPECT_FALSE(qdfa->Match("10111"));
}

// Every active state belongs to exactly one part.
TEST(OwnerQuasiDeterminize, PartsPartitionActiveStates) {
  auto [nfa, description] = BuildThompsonNfa("(0|1)*.0.(0|1).(0|1).(0|1)");
  const SeparatedStates<4> separated_states = SeparateStates<4>(description);
  const auto parts = ComputeOwnedParts<4>(
      nfa, separated_states, ComputeBoundaries<4>(nfa, separated_states));
  ASSERT_TRUE(parts.has_value());
  const std::vector<bool> active = ActiveStates(nfa);
  for (uint32_t state = 0; state < nfa.StatesCount(); state++) {
    int count = 0;
    for (const auto& part : *parts) {
      count += std::binary_search(std::begin(part), std::end(part), state);
    }
    EXPECT_EQ(count, active[state] ? 1 : 0) << state;
  }
}

// Thompson automata always admit an ownership, since every state has at most
// one transition labelled with a symbol.
template <int K>
void ExpectAgreesWithNfa(SeparatorWeight weight) {
  for (const std::string& expression : RandomTestExpressions(40)) {
    const auto [nfa, qdfa] = Build<K>(expression, weight);
    ASSERT_TRUE(qdfa.has_value()) << expression;
    for (const std::string& word : AllWords("01", 10)) {
      EXPECT_EQ(qdfa->Match(word), nfa.Match(word))
          << K << " components, weight " << static_cast<int>(weight)
          << ", expression \"" << expression << "\", word \"" << word << "\"";
    }
  }
}

TEST(OwnerQuasiDeterminize, AgreesWithNfa) {
  for (SeparatorWeight weight :
       {SeparatorWeight::kStates, SeparatorWeight::kSymbols}) {
    ExpectAgreesWithNfa<2>(weight);
    ExpectAgreesWithNfa<3>(weight);
    ExpectAgreesWithNfa<4>(weight);
    ExpectAgreesWithNfa<6>(weight);
    ExpectAgreesWithNfa<8>(weight);
  }
}

}  // namespace
}  // namespace sqdfa
