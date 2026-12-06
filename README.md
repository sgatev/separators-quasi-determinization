<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)"
            srcset=".github/assets/header-dark.svg">
    <img alt="Separators for Quasi-Determinization of Finite-State Devices"
         src=".github/assets/header-light.svg"
         width="420">
  </picture>
</div>

An independently continued M.Sc. thesis, originally prepared at Sofia University
St. Kliment Ohridski and not defended. See the "About this version" note at the
start of the PDF.

[Read](https://sgatev.github.io/separators-quasi-determinization/thesis.pdf) or
[download](https://github.com/sgatev/separators-quasi-determinization/releases/download/thesis-latest/thesis.pdf)
the latest thesis.

Determinizing a finite-state automaton can blow up the number of states
exponentially. The thesis studies automata whose graphs contain a separator: a
set of states `X` whose removal splits the rest into components `Q_1, …, Q_k`
with no transitions between them. For such automata, a _quasi-deterministic_
automaton keeps one deterministic quasi-state per component and synchronizes the
components through the separator. It processes a word in `O(k)` time per symbol
and needs at most `2^{|P_i|}` quasi-states in its `i`-th component, where the
parts `P_i` split the final states and the sources of non-ε transitions among
the components. For regular expressions with `m` symbol occurrences, the `|P_i|`
sum to at most `m + 1`. The same approach applies to functional finite-state
transducers of bounded variation.

## Repository

| Directory           | Contents                                                                                                                                  |
| ------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| [`thesis/`](thesis) | LaTeX sources of the thesis. Build with `thesis/build.sh` (needs `latexmk` and XeLaTeX).                                                  |
| [`lean/`](lean)     | Lean 4 + Mathlib formalization of the main results, with a map from the thesis to the Lean names. See [`lean/README.md`](lean/README.md). |
| [`impl/`](impl)     | C++20 implementation of the constructions for automata, with tests and benchmarks. See [`impl/README.md`](impl/README.md).                |

```sh
(cd impl && bazel test -c opt --config=opt //...)   # implementation tests
(cd lean && lake exe cache get && lake build)       # formalization
./thesis/build.sh                                   # thesis PDF
```
