# Implementation

C++20 implementation of the constructions in the thesis: Thompson automata, separators,
the subset construction, Algorithm `quasi_det_sfsa` (`quasi_determinize.h`) and the
per-component construction (`eager_quasi_determinize.h`, Algorithm
`quasi_det_sfsa_components`).

Imported from the original `qdfa` repository (2019–2020) without its history.

```sh
bazel test -c opt --config=opt //...   # unit tests
bazel run -c opt --config=opt //:main   # benchmark on the thesis' expressions
bazel run -c opt --config=opt //:bench  # matching throughput (needs system libraries, see below)
```

Requires Bazel 7 or later (Bzlmod); dependencies come from the Bazel Central Registry,
except Vectorscan or Hyperscan and PCRE2 for `bench`, which are taken from the system
(`brew install vectorscan pcre2` or `apt install libhyperscan-dev libpcre2-dev`).

## Changes since the import

- Fixed undefined behaviour in both quasi-determinization algorithms: since a refactoring in
  January 2020, `absl::c_set_union`/`c_set_intersection` wrote through `begin()` of empty
  vectors, which crashed at the first call. They now write through `std::back_inserter`.
- Migrated the build from `WORKSPACE` to `MODULE.bazel`, which Bazel 9 requires, and
  loaded the C++ rules from `rules_cc`. `-Wall -Werror` now apply only to this
  project's sources.
- Fixed a missing `#include <stack>` and a `-Wrange-loop-construct` warning.
- Updated the tests to the current API. They now check that the DFA and both QDFA
  constructions (with 2 and 3 components) agree with the NFA on all words up to length 10.
- `main` runs the expressions of the thesis' comparison tables, including the larger
  `(0|1)*.0.(0|1)^20`, and prints the number of main-loop iterations of both algorithms.
- Both algorithms skip quasi-states that were already processed. Previously a state pushed
  twice before being processed was processed twice; the resulting tables were the same.
- Separators can balance either the number of states or the number of symbol occurrences
  (`SeparatorWeight`, default `kSymbols`), as in Theorem `thompson_separator_symbols`. The
  symbol-balanced descent stops at symbol nodes. `main` runs both variants and prints `|X|`,
  `|Q_i|` and the number `m_i` of essential states in each component. The tests cover both.
- Fixed `BuildConcat`, which added 2 to `states_count` although concatenation adds no states.
  This only changes the 3-component state-balanced separator of `(a.b.c...)`; all state,
  transition and iteration counts in the thesis' tables are unchanged.
- Fixed the separator construction for more than 2 components: when the descent cut a child
  out of a union, `FindInternal` rewrote the cut child instead of the union, so some states
  belonged to two components and others to none. This changed the 3-component results for
  `(a|b|c|...).(a|b|c|...)*`. `separator_test` now checks that separations of 200 random
  expressions are partitions without transitions between components, for up to 16
  components, and the QDFA tests use 40 random expressions.
- `Qdfa::Match` rejects a word once no NFA state is reached. Previously a symbol outside the
  alphabet could make it read past the tables of the lazy construction.
- `bench` measures matching throughput. All devices are converted to dense arrays first (the
  `Match` functions of `Dfa` and `Qdfa` follow linked lists of transitions), and the NFA is
  simulated with bit sets. Every device is checked against the NFA on 2000 random words.
  It measures two tasks: membership of the whole input, and counting every prefix of the
  input in the language. For comparison it runs RE2 (from the Bazel Central Registry),
  PCRE2 with JIT and Vectorscan, the ARM port of Hyperscan, with idiomatic patterns such
  as `[01]*0[01]{20}`. PCRE2 and Vectorscan (or Hyperscan on x86 Linux) are taken from the
  system (`third_party/system_library.bzl`), so `bench` is tagged `manual` and is not built
  by `bazel test //...`.
- `boundary_quasi_determinize.h`: the construction with boundaries (thesis §3.6). Boundaries
  are computed from the transitions (`ComputeBoundaries`). Separator states are bit masks
  over `X` (`|X| ≤ 64`), and `η_i` is a table of `2^{|X_i|}` entries per row. `main` runs it for
  2 to 16 components; the tests compare it with the NFA for 2 to 8 components.
- `owner_quasi_determinize.h`: the construction with parts (thesis §3.7). Quasi-states record
  only the active states (`ActiveStates`: the final state and the sources of transitions
  labelled with symbols), and every active separator state is owned by one component
  (`ComputeOwnedParts`). It shares the tables and the traversal with the construction with
  boundaries (`QuasiDeterminizeParts`, `BoundaryQdfa`). `main` runs it next to the construction
  with boundaries and prints, for both, the numbers of reachable quasi-states per component
  (`ReachableQuasiStatesCount`); the tests compare it with the NFA for 2 to 8 components.
- `BoundaryQdfa` lays out the separator state as one field of `|X_i|` bits per component, so
  that component `i` reads its boundary with one shift and one mask instead of a loop over
  `X_i`. A separator state in several boundaries has a bit in each field, so `Σᵢ |X_i| ≤ 64`
  is required. This made the traversal 1.2 to 2.8 times faster, most for many components.
- `BoundaryQdfa` matches with a table that composes `tau` and `eta`: `steps[σ][row << |X_i| |
  mask]` is the value of `tau` on `eta(row, mask)` and `σ`, so a symbol costs one dependent
  look-up per component instead of two. Each entry also records whether `eta(row, mask)` is
  final, so counting matching prefixes needs no separate look-up of final states. The table
  has `|Σ|` entries per entry of `eta`, plus a position for the start state. The construction
  and its counts are unchanged. This made matching 1.1 to 1.7 times faster, most for counting
  prefixes with many components.
- The steps are packed into 64 bits when they fit: the separator fields in the low `W` bits,
  the finality in bit `W` and the row above it (`packed_steps`). A component ORs its whole
  step into the separator state, since `Compress` reads only its own field, and finality
  becomes one bit of the union. Otherwise `BoundaryQdfa` keeps the 16-byte `Step`, which
  among the bench devices happens only for 16 components on `(a|b|c|...).(a|b|c|...)*`
  (`W = 59`). This made matching another 1.2 to 2.8 times faster, most where the tables
  fall out of the cache. The tests compute the answers of the NFA once per expression, which
  brings the unoptimized run of `boundary_quasi_determinize_test` from over 300 s to 20 s.
- The per-component algorithm computes the `eta` entries once per distinct result of `tau`,
  instead of once per (quasi-state, symbol) pair. The constructed device is unchanged.
