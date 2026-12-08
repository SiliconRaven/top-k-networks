# Reviewing the four-selection theorem

For every $n\ge 6$, the minimum number of compare-exchange gates needed to put the four largest inputs on four fixed wires, in any order, is $3n-10$. In particular the minimum for 14 inputs is 32.

## Read the statement first

Start with [`Review.fourLargest`](Audit.lean). It uses natural numbers and spells out the comparison between selected and unselected outputs. The lower bound holds even if correctness is required only on distinct inputs. The upper bound allows ties.

[`TopK.optimalValues`](TopK.lean) states the result for any linear order with at least two possible values. All gates and output positions are fixed before the input is chosen. The attaining network uses increasing wire indices and the last four outputs. The lower bound allows arbitrary orientations and any fixed choice of four outputs. There are exactly $n$ wires and no fan-out.

These are the definitions to inspect independently of the proof.

* [Basic](TopK/Basic.lean) defines a gate on two distinct wires and the Boolean selection predicate.
* [Threshold](TopK/Threshold.lean) defines ordinary min/max execution. It proves that execution permutes the input, preserves the right multiplicities above every threshold, and that selection on a nontrivial linear order is equivalent to Boolean selection.
* [Standard](TopK/Standard.lean) defines the increasing orientation and the last four wires. It proves that a directed construction can be rewired to meet these conventions without adding gates.

## Rebuild and audit

Use a fresh checkout with Lean 4.24.0 and Lake. [The manifest](lake-manifest.json) pins mathlib and its dependencies. The first command below is optional and obtains the upstream mathlib build cache. The project ships no compiled proofs.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The last command checks the expanded statement and prints the transitive axioms of the main results, both prefix exclusions, and all 15 finite exclusions. Only `propext`, `Classical.choice` and `Quot.sound` are expected. Alternatively, `python check.py proof` builds and audits this list automatically. Neither Python nor Node.js is required for the Lean proof.

## Proof map

| Part of the argument | Lean entry points |
|---|---|
| Five-wire construction by strong induction | [Upper](TopK/Upper.lean) proves the base, extension, merge and extraction steps on actual gate lists |
| Reduction to a six-light-wire cut | [Normal](TopK/Normal.lean), [Budget](TopK/Budget.lean), [Project](TopK/Project.lean), [ProjectionBudget](TopK/ProjectionBudget.lean) |
| Exclusion of finite tests | [Checker](TopK/Finite/Checker.lean), [Dual](TopK/Finite/Dual.lean), [Bridge](TopK/Finite/Bridge.lean), [BlockedCases](TopK/Finite/BlockedCases.lean), [Rows](TopK/Rows.lean) |
| Witnesses forced by the prefix | [Witness](TopK/Witness.lean), [Four](TopK/Four.lean), [Constraints](TopK/Constraints.lean), [Colors](TopK/Colors.lean) |
| Four-root contradiction | [Stable4](TopK/Stable4.lean) |
| Three-root contradiction | [Track](TopK/Track.lean), [Alert](TopK/Alert.lean), [Collide](TopK/Collide.lean), [Stable3](TopK/Stable3.lean), [Prefixes](TopK/Prefixes.lean) |
| Final composition | [`TopK.lower`, `TopK.optimal`, `TopK.optimalValues`](TopK.lean) |

The written [reduction](sorting/selection.md) splits the four-root cut according to the final number of roots. The Lean proof treats both cases together. It proves that every gate **before** the cut increases the weight potential, then uses the same projection and four-root contradiction even if a later gate has zero gain. It does not rely on the separate last-waste argument in [selector40](sorting/selector40.md) or the count of 738 sequences in [selector42](sorting/selector42.md).

## Finite computations

The names below are in `TopK.Finite`. [The literal input rows](TopK/Finite/BlockedCases.lean) use bit 0 for wire 0. A `Blocked` theorem excludes every network within the specified budget that concentrates all these test rows into at most four fixed positions. The test wires may be embedded in a larger wire set.

| Theorems | Cases |
|---|---|
| `blocked0` through `blocked8` | The nine rows of the [three-root table](sorting/selector33.md), in order |
| `blocked9` through `blocked12` | The four-root cases with distinct owners, a reduced budget, overlapping witnesses, or an extra heavy wire, respectively |
| `blocked13`, `blocked14` | Additional six-wire base cases with zero or one double wire |

The [column model](TopK/Finite/Model.lean) permits arbitrary permutations at each step. The soundness theorems justify the finite pruning rules. The closed obligations are computed with `decide +kernel`. The proof neither assumes solver verdicts nor uses native evaluation. The original Python and JavaScript enumerators remain available as cross-checks.

## Scope and provenance

The proof uses the weight method discussed by [Tomar](https://hexagonmath.org/pdf/2611.00374v1) and the construction attributed to Green in [Knuth's errata](https://marcinciura.github.io/all3-prepre.pdf#page=34). It imports no external sorting-network lower bounds. The proofs and Lean 4 formalization were generated by **GPT6.2astra** under direction by SiliconRaven. **This repository has not undergone human review or external peer review**, and priority remains outstanding.

The theorem concerns comparator count. It does not assert optimal depth, certify the Python generator at every size, or establish an optimality result for ordered Top‑3. Code and Lean proofs are licensed under [Apache-2.0](LICENSE); the paper in [`paper/`](paper/) is licensed under [CC BY 4.0](paper/LICENSE).
