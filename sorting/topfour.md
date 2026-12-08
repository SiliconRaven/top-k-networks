# Selecting the Four Largest Elements Using Five-Wire States

For every $n \ge 6$, the constructions below use exactly $3n - 10$ comparators to place the four largest inputs on four designated output wires without requiring internal order. The sequential construction adds two wires at a time; the binary-tree construction achieves the same gate count in $O(\log n)$ depth. At $n = 14$, it produces 32 gates and depth 10.

The core sequential step is adapted from M. W. Green's 11-input diagram in [Knuth's TAOCP Volume 3 errata, p. 34, Exercise 5.3.4–20(b)](https://marcinciura.github.io/all3-prepre.pdf#page=34). The five-wire inductive proof, 6-input base case, and 14-gate two-state merger were derived by **GPT6.2astra**; this note has not undergone human peer review, and no claim of priority is made. Only the upper bound is proved here.

## Five-Wire State

A directed comparator $(i, j)$ sends the smaller value to wire $i$ and the larger value to wire $j$. For every Boolean input of Hamming weight at most $4$, we require all $1$s to remain on five active wires $(a, b, c, d, e)$, and

$$
d = 1,\ e = 0 \quad\Longrightarrow\quad a + b + c \ge 2. \tag{1}
$$

It suffices to check inputs of weight at most $4$. Once every weight-4 input lands all four $1$s on the designated four output wires, monotonicity ensures every heavier input fills those four wires as well, while lighter inputs keep all $1$s by the state invariant. Because thresholding commutes with comparators on any total order, the final four wires hold the four largest inputs.

## Sequential Construction

The 5-input base uses one gate $(d, e)$. The 6-input base on $(x, a, b, c, d, e)$ uses four gates

$$
(d, e),\ (x, a),\ (x, b),\ (x, d)
$$

and discards $x$, which equals the minimum of five values other than $c$, hence $0$. If $d = 1$ and $e = 0$ afterward, then $d$ inherited the minimum of the original $x, a, b$, so $a = b = 1$.

To add two new wires $f, g$ to an existing five-wire state $(a, b, c, d, e)$, use six gates

$$
(f, g),\ (a, c),\ (a, e),\ (a, f),\ (b, d),\ (b, f),
$$

discard $a, b$, and take $(c, d, e, f, g)$ as the next state. Let unprimed letters denote the values immediately after $(f, g)$, so $f \le g$, and write juxtaposition for AND. Put $t = ace$ and $s = bd$. The discarded wires equal $tf$ and $s(f \lor t)$. Having $tf = 1$ requires $a, c, e, f, g$ all to be $1$. Having $s(f \lor t) = 1$ implies either $st = 1$ (all five old wires are $1$) or $sf = 1$ (so $b, d, f, g$ are $1$, and either $e = 1$ or (1) forces at least one of $a, c$ to be $1$). Hence both discarded wires are $0$.

The five retained wires equal

$$
(a \lor c,\ b \lor d,\ ac \lor e,\ f \lor t \lor s,\ g).
$$

If the fourth coordinate is $1$ and the fifth is $0$, then $f = 0$, so $t = 1$ or $s = 1$. The former forces the first and third coordinates to be $1$; the latter forces the second coordinate to be $1$, and either $e = 1$ or (1) forces $a \lor c = 1$. Thus (1) is preserved.

Starting from $n = 5$ (odd) or $n = 6$ (even) yields a five-wire state in exactly $3n - 14$ gates. Finally, applying $(a, b), (a, e), (a, c), (a, d)$ moves the minimum to $a$ and discards $a$, completing four-selection in $3n - 10$ gates.

## Merging Two Five-Wire States

Label two five-wire states $(a, b, c, d, e)$ and $(f, g, h, i, j)$. The table below lists 14 comparators; gates on the same row execute in parallel.

| Layer | Comparators |
|---|---|
| 1 | $(f, d), (j, a), (c, h), (e, b)$ |
| 2 | $(a, d), (f, c), (j, h), (b, i)$ |
| 3 | $(e, j), (g, a), (b, c)$ |
| 4 | $(a, j), (g, c)$ |
| 5 | $(a, c)$ |

The new five-wire state is $(d, i, j, c, h)$. The **local merge lemma** states that if both input states satisfy (1) and their combined Hamming weight is at most $4$, then the output state satisfies (1) and preserves all $1$s. This is verified exhaustively by the script below and by Lean kernel reduction.

```python
from itertools import product

def valid(v):
    a, b, c, d, e = v
    return not d or e or a + b + c >= 2

for bits in product(range(2), repeat=10):
    if sum(bits) > 4 or not valid(bits[:5]) or not valid(bits[5:]):
        continue
    t = dict(zip("abcdefghij", bits))
    for a, b in "fd ja ch eb ad fc jh bi ej ga bc aj gc ac".split():
        t[a], t[b] = min(t[a], t[b]), max(t[a], t[b])
    out = [t[i] for i in "dijch"]
    if not valid(out) or sum(out) != sum(bits):
        raise ValueError(bits)
```

For $n \ge 10$, split into $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$ wires, build their five-wire states recursively, and merge them with the table above (using the sequential construction for leaves of size $5$ through $9$). Since $14 + (3n_1 - 14) + (3n_2 - 14) = 3n - 14$, the exact gate count is preserved. The merge tree has logarithmic height with $5$ layers per level, and leaves plus extraction add constant depth, giving depth $O(\log n)$.

## Reproducibility and Scope

The [generator](topfour.py) directly outputs standard ascending comparators ($i < j$). It converts directed gates by running them on a strictly increasing reference input and relabeling wires by their reference values at each step; each gate preserves its two reference labels as a set and routes the smaller value to the smaller label, so the transformation is a pure wire relabeling placing the four selected outputs on the last four wires.

The [Lean 4.24.0 file](TopFour.lean) verifies the five Boolean local lemmas (base 5, base 6, $+2$ step, merge, and extraction) by kernel reduction with zero axiom dependencies. See also the [arbitrary-$n$ induction](../TopK/Upper.lean), [zero-one principle](../TopK/Threshold.lean), and [standard rewiring](../TopK/Standard.lean). The formal Lean theorem certifies the exact comparator count $3n - 10$; gate-by-gate equivalence of the Python generator at arbitrary $n$ and the asymptotic $O(\log n)$ depth bound are not formalized in Lean.

Running `python sorting/topfour.py 14 --verify` checks all $\binom{14}{4} = 1001$ weight-4 inputs, yielding 32 gates and depth 10. That 14-input network also has a standalone [Lean proof](Select4.lean) over arbitrary decidable total preorders. For the matching lower bound, see [selection.md](selection.md).
