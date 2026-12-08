# Selecting the Four Largest of $n$ Inputs

**Computer-assisted proof notes.** For every integer $n \ge 6$, consider a fixed-wiring network of two-input comparators that places the four largest values on four designated output wires in arbitrary order. The minimum number of comparators is

$$
\widehat U_4(n) = 3n - 10.
$$

This document preserves the original computer-assisted reduction produced by **GPT6.2astra**. A subsequent [general Lean 4 proof](../TopK.lean) certifies the full equality for all $n \ge 6$, unifying the first two rows of the case table below into a single four-root argument and checking all finite exclusions directly inside the Lean kernel (see the [review guide](../REVIEW.md)). This work has not undergone human peer review, and no claim of priority is made.

[Tomar's preprint](https://hexagonmath.org/pdf/2611.00374v1) proves the general lower bound $3n - 11$, confirms $\widehat U_4(n) = 3n - 10$ for $6 \le n \le 12$, and leaves $n \ge 13$ open. That preprint attributes the $3n - 10$ upper bound to Green and the exactness conjecture to Knuth. We follow the same weight method, but the proof below relies neither on large-scale search nor on 13- or 14-input sorting-network lower bounds.

## Model and Upper Bound

Each comparator outputs the minimum and maximum of its two inputs. Free wire permutations are permitted, and all output positions are fixed in advance independently of the input. Wire duplication (fan-out), extra ancilla wires, and adaptive gate choices are disallowed. Ties are counted with multiplicity.

Thresholding inputs to $0$ or $1$ turns each comparator into AND and OR. Comparators are coordinatewise monotone and preserve the total number of $1$s. If every Boolean input of Hamming weight 4 sends all four $1$s into the designated four outputs, then any input of weight $> 4$ fills those four outputs by monotonicity, and any input of weight $< 4$ cannot place a $1$ outside them by dominating it with a weight-4 input. Holding at every threshold guarantees exact top-4 selection over any total order.

The [upper-bound proof and generator](topfour.md) maintain a five-wire state capturing all values in a block that can still enter the top 4. Merging two five-wire states takes 14 gates and 5 layers, yielding exact size $3n - 10$ and depth $O(\log n)$. At $n = 14$ this gives **32 gates and depth 10** (depth optimality is left open).

## Lower-Bound Budget

Call a wire *lit* when its Boolean value is $1$. Its *weight* $w$ is the minimum Hamming weight of an original input that lights it, capped at $5$. Its *level* is $\lceil \log_2 w \rceil$. Wires of weight $1$ are *roots*, wires of weight $2$ are *doubles*, and together they are *light*. Wires of weight $3$ or $4$ are *heavy*, and wires of weight $5$ are *dead* (always dark on inputs of weight $\le 4$). The roots partition the original input points according to single-$1$ inputs; when two roots compare, the OR output gets the union of their groups, and otherwise each root follows its OR output.

Suppose a gate has input weights $a \le b$. Its OR output has weight $a$, and its AND output has weight $c$ satisfying $b \le c \le \min(a + b, 5)$ (taking the union of minimal witnesses and applying monotonicity). Thus the sum of levels increases by $0$ or $1$ at each gate. A gate with $0$ increase is *wasted*. Let $\sigma$ be the number of wasted gates and $\varepsilon$ the sum of levels of the four designated outputs (all remaining outputs must be dead). Since the initial level sum is $0$, the total gate count is exactly

$$
3(n - 4) + \varepsilon + \sigma.
$$

If the network has fewer than $3n - 10$ gates, then $\varepsilon + \sigma \le 1$.

* If all four outputs are roots ($\varepsilon = 0$), there must be exactly one waste ($\sigma = 1$). At least one root-root merge creates a weight-2 wire, yet no weight-2 or weight-3 wire survives to the end. The last gate eliminating weight 2 or 3 must compare with a root (otherwise OR keeps weight 2 or 3), and only $(1, 3) \to (1, 4)$ achieves this, with zero level gain.
* Otherwise, the outputs consist of three roots and one double ($\varepsilon = 1$), with no waste anywhere ($\sigma = 0$). In particular, no root can compare with a weight-3 wire, and every gate involving a heavy wire must send its AND output to weight 5 (dead).

## Cross-Section Projection

The number of light wires drops from $n$ to $4$ by at most $1$ per gate. Choose a cross-section with exactly six light wires, consisting of $k$ doubles and $6 - k$ roots, together with $r$ heavy wires. Because the number of roots never increases, $0 \le k \le 3$. The prefix uses at least the current level sum $k + 2r + 3(n - 6 - r)$ gates, leaving at most $7 - k + r$ gates in the suffix.

Keep the six light wires plus any $b$ heavy wires, mark all remaining wires, and set the marked wires to $0$ during testing. When a gate has one marked input, mark its AND output; when both inputs are marked, mark both outputs. On test inputs with all marked wires $0$, every gate touching a marked wire acts as fixed wiring and can be deleted. In the original network, marked wires always have weight at least $3$; the number of marked heavy wires drops from $r - b$ to $0$ by at most $1$ per marked gate, so at least $r - b$ gates are removed. The projected network has at most $7 - k + b$ gates. By suffix monotonicity, every reachable weight-$\le 4$ cross-section vector and every sub-vector of it must route all its $1$s into the four designated outputs.

## Complete Case Split

Six-input unordered top-4 selection requires at least $8$ gates: adding one gate on the other two outputs gives an ordered bottom-2 selector, and by order reversal the [ordered top-2 lower bound](top3.md) requires $2 \cdot 6 - 3 = 9$ gates.

When $k = 0$, any four of the six roots can be lit by picking one representative each, contradicting the 7-gate budget. When $k = 1$, any two-point witness of the double lies in a single root (otherwise two points would light two roots and the double). Prepending one gate sending OR to that root and AND to the double makes every weight-4 output mask of that gate realizable at the cross-section (use the witness pair when the double is lit, and single representatives for the other lit roots), yielding a $\le 7$-gate six-input selector, contradiction.

| Output weights | Remaining six light wires | Proof |
|---|---|---|
| 1,1,1,1 | Four roots, two doubles | [Unique waste gate and last root merge](selector40.md) |
| 1,1,1,2 | Four roots, two doubles | [Two-point witnesses during four stable roots](selector42.md) |
| 1,1,1,2 | Three roots, three doubles | [Last two root merges and co-lit witnesses](selector33.md) |

The first row cannot have three roots and three doubles because root count cannot increase. The three proofs rule out every row, so fewer than $3n - 10$ gates is impossible. Combining with the upper bound yields the equality.

## Reproducible Evidence

Run `python check.py proof` from the repository root (requiring Lean 4.24.0 and pinned Mathlib) to check the general theorem and axiom dependencies. Independently, run `python check.py top4` (requiring Python, Node.js, and Lean 4.24.0) to replay the original artifacts:

* The [column enumerator](selector-independent.py) covers both finite cross-section lemmas; the [four-root](selector42.js) and [three-root](selector-direct.js) row enumerators cross-check them using different representations. Since wire relabeling is free, fixing one orientation per gate loses no generality.
* The 14-input network from the [generator](topfour.py) is compared gate-by-gate with the [Lean network](Select4.lean) and tested on all 1,001 weight-4 inputs. The kernel theorem `Select4.ordered_correct` verifies that for every decidable total preorder and threshold, the four designated outputs hold $\min(4, \text{count})$ values meeting the threshold.
* The [local construction lemmas](TopFour.lean) certify the base-5, base-6, $+2$ extension, binary merge, and extraction steps. The [general construction](../TopK/Upper.lean) re-verifies these steps and completes the induction for all $n \ge 6$.
