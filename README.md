# Top-K Selection Networks

[Short Paper (PDF)](paper/main.pdf) · [Paper Source (LaTeX)](paper/main.tex) · [Top-4 Main Theorem (Lean)](TopK.lean) · [Audit Entry Point](Audit.lean) · [Review Guide](REVIEW.md)

Fixed-wiring networks of two-input compare-exchange gates that either output the **three largest values in descending order** (ordered Top-3) or route the **four largest values onto four fixed wires in arbitrary order** (unordered Top-4). Ties are counted with multiplicity. Size is measured by comparator count and depth by parallel comparison layers.

> **Provenance & Review Status:** The mathematical proofs and Lean 4 formalizations in this repository were produced by **GPT6.2astra** under problem selection and direction by SiliconRaven. **This repository and the accompanying paper have not undergone human review or external peer review**, and priority against the full literature has not yet been independently verified. For the main unordered Top-4 theorem ($\widehat{U}_4(n) = 3n - 10$ for all $n \ge 6$), correctness is enforced by the Lean 4.24.0 kernel and can be audited by inspecting the top-level definitions in [`Audit.lean`](Audit.lean) and replaying the build below.

---

## Summary of Results

| Task | Exact Minimum Size | 14-Input Construction | Formalization & Proofs |
|---|---|---|---|
| **Unordered Top-4** | $\widehat{U}_4(n) = 3n - 10$ for all $n \ge 6$ | 32 gates, depth 10 (depth optimality open; general construction has $O(\log n)$ depth) | **Full Lean 4 proof** ([`TopK.lean`](TopK.lean), [`Audit.lean`](Audit.lean)) · [Paper](paper/main.pdf) · [Lower bound notes](sorting/selection.md) · [Upper bound notes](sorting/topfour.md) · [Generator](sorting/topfour.py) · [14-input Lean](sorting/Select4.lean) |
| **Ordered Top-3** | $T_3(n) = 2n - 5 + \lceil \log_2 n \rceil$ for all $n \ge 3$ | 27 gates, depth 7 (simultaneously attains size and size-independent depth lower bounds) | Paper optimality proof ([`sorting/top3.md`](sorting/top3.md)) · [Generator](sorting/top3.py) · [14-input Lean](sorting/Top3.lean) |

### What Is Machine-Checked in Lean 4

1. **Unordered Top-4 exact comparator complexity for every $n \ge 6$** (`Review.fourLargest` in [`Audit.lean`](Audit.lean), `TopK.optimalValues` in [`TopK.lean`](TopK.lean)):
   - **Upper bound:** For every $n \ge 6$ and every nontrivial linear order (allowing ties), there exists a standard ascending comparator network (`lo < hi`) of length $3n - 10$ placing the four largest inputs on the last four wires.
   - **Lower bound:** For every $n \ge 6$, any comparator network on $n$ wires—even allowing arbitrary gate orientations and any four fixed output wires, and requiring correctness only on injective inputs—must contain at least $3n - 10$ gates.
   - **Zero external solver trust:** All 15 finite packing exclusions (`TopK.Finite.blocked0` through `blocked14`) are checked directly inside the Lean 4 kernel via `decide +kernel` with a formally verified search checker (`TopK/Finite/Checker.lean`).
   - **Standard axioms only:** Every audited theorem depends solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, zero `native_decide`, and `warningAsError = true`.
2. **Concrete 14-input networks** ([`sorting/Top3.lean`](sorting/Top3.lean) and [`sorting/Select4.lean`](sorting/Select4.lean)):
   - Certify exact gate count, parallel depth, conflict-free layering, and threshold correctness on every decidable total preorder.
3. **Not formalized in Lean:**
   - The asymptotic $O(\log n)$ depth bound of the Top-4 binary-merge construction (only comparator count $3n - 10$ is formalized for general $n$, and depth 10 is formalized at $n = 14$).
   - Gate-by-gate equivalence of the Python generators at arbitrary $n$.
   - The general size and depth lower bounds for ordered Top-3 (which remain paper proofs in [`sorting/top3.md`](sorting/top3.md)).

---

## Reproducing the Proofs

### 1. Verify the General Top-4 Theorem in Lean 4

Requires [Lean 4.24.0](lean-toolchain) and Lake (e.g., via [`elan`](https://github.com/leanprover/elan)). Mathlib and all dependencies are pinned in [`lake-manifest.json`](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The final command checks the expanded statement `Review.fourLargest` and prints the transitive axioms of all main theorems and all 15 finite exclusions (`blocked0`–`blocked14`). Only `propext`, `Classical.choice`, and `Quot.sound` should appear.

Equivalently, run the automated build and axiom audit (Python 3.10+):

```sh
python check.py proof
```

See [`REVIEW.md`](REVIEW.md) for a detailed guide to auditing the top-level definitions and proof architecture.

### 2. Replay Concrete Networks and Independent Enumerators

Requires Python 3.10+, Node.js, and Lean 4.24.0 (no Mathlib or third-party Python/Node packages needed). Ensure `lean` and `node` are on `PATH`, or set the `LEAN` environment variable to the full path of the `lean` binary.

```sh
python check.py top3 top4
```

This checks the 14-input generators gate-by-gate against the standalone Lean networks, tests 470 Top-3 and 1,001 Top-4 Boolean inputs, cross-checks all 13 original finite obstructions with independent column-based Python ([`sorting/selector-independent.py`](sorting/selector-independent.py)) and row-based JavaScript ([`sorting/selector-direct.js`](sorting/selector-direct.js), [`sorting/selector42.js`](sorting/selector42.js)) enumerators, and audits the standalone Lean files.

Running `python check.py` with no arguments executes all three suites (`proof`, `top3`, and `top4`).

### 3. Generate Networks for Any $n$

Requires only Python 3.10+ (standard library):

```sh
python sorting/top3.py 14
python sorting/topfour.py 14 --verify
```

Wires are 0-indexed. Each gate `(i, j)` sends the minimum to wire `i` and the maximum to wire `j`. For large $n$, call `sorting.top3.top3(n)` or `sorting.topfour.network(n)` directly in Python to skip combinatorial verification.

### 4. Recompile the Short Paper

The paper source is a self-contained LaTeX file at [`paper/main.tex`](paper/main.tex) (compiled PDF at [`paper/main.pdf`](paper/main.pdf)):

```sh
tectonic paper/main.tex
# or: pdflatex paper/main.tex && pdflatex paper/main.tex
```

---

## Repository Layout

| Path | Contents |
|---|---|
| [`paper/main.tex`](paper/main.tex), [`paper/main.pdf`](paper/main.pdf) | Short paper presenting the exact $\widehat{U}_4(n) = 3n - 10$ proof, $O(\log n)$-depth construction, and Lean 4 formalization |
| [`Audit.lean`](Audit.lean), [`TopK.lean`](TopK.lean), [`REVIEW.md`](REVIEW.md) | Top-level Lean 4 statements, axiom audit, and reviewer guide |
| [`TopK/`](TopK/) | Complete Lean 4 formalization of $\widehat{U}_4(n) = 3n - 10$ (upper bound, zero-one principle, weight/fuel budget, marking projection, kernel-checked finite exclusions, four-root and three-root contradictions) |
| [`sorting/`](sorting/) | Original English proof notes, Python generators, independent Python/JS enumerators, standalone 14-input Lean proofs, and baseline comparison network |
| [`check.py`](check.py) | End-to-end replay and axiom audit script |

---

## Background & References

- V. E. Alekseev, *Sorting algorithms with minimum memory*, Kibernetika 5(5), 99–103, 1969 (general lower bound $\widehat{U}_t(n) \ge (n - t)\lceil \log_2(t + 1) \rceil$).
- D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed., 1998, §5.3.4, and [Errata, Exercise 5.3.4–20(b)](https://marcinciura.github.io/all3-prepre.pdf#page=34) (attributing the $3n - 10$ construction to M. W. Green).
- A. C.-C. Yao, *Bounds on selection networks*, SIAM Journal on Computing 9(3), 566–582, 1980.
- T. S. Tomar, [*Exact sizes of networks that select the three or four largest of $n$ elements*](https://hexagonmath.org/pdf/2611.00374v1), preprint, 2026 (proving $\widehat{U}_4(n) \ge 3n - 11$, verifying $6 \le n \le 12$, and leaving $n \ge 13$ open).
- Comparison baseline [`sorting/baseline14.txt`](sorting/baseline14.txt): [Bert Dobbelaere's N14L51D10](https://bertdobbelaere.github.io/sorting_networks.html#N14L51D10) (prunes to 36 gates, depth 8 for ordered Top-3).

---

## License

- **Code, Lean 4 formalization, scripts, and notes:** Licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).
- **Paper ([`paper/main.tex`](paper/main.tex), [`paper/main.pdf`](paper/main.pdf)):** Licensed under [Creative Commons Attribution 4.0 International](paper/LICENSE) (`CC-BY-4.0`).
