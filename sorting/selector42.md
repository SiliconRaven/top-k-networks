# Four-Root, Two-Double Case for Unordered Four-Selection

**Lemma.** Suppose an unordered four-selection network of length $3n - 11$ terminates with three roots and one double and has zero waste throughout. Then no cross-section can contain four roots and two doubles. Below we preserve the original finite-enumeration proof; the [Lean formalization](../TopK/Stable4.lean) uses a more general four-root condition. See [selection.md](selection.md).

## Terminology and Cross-Section

The *weight* of a wire is the minimum number of input $1$s required to light it, capped at $5$. Roots, doubles, heavy wires, and dead wires have weights $1$, $2$, $3$ or $4$, and $5$, respectively. Roots partition the input points via single-$1$ inputs, follow OR, and merge groups at root-root gates. Any two-point witness of a double belongs to a single root group (otherwise two roots plus the double would give three lit wires on two $1$s). Zero waste means every gate increases the sum of $\lceil \log_2 w \rceil$ by $1$. For input weights $a \le b$, OR keeps $a$ and AND gets weight between $b$ and $\min(a + b, 5)$. Thus roots cannot compare with weight-3 wires, root-double gates send AND to weight $3$, and weight-3 vs. double gates must send AND to weight $5$ (dead).

Fix a cross-section with four roots and two doubles, plus $r$ heavy wires; exactly $5 + r$ gates remain. Mark all wires outside the six light wires. A gate with one marked input marks AND; one with two marked inputs marks both outputs. Marked wires keep actual weight $\ge 3$ and all end at weight $5$; each marked gate kills at most one marked heavy wire, so at least $r$ gates are marked. Setting all marked wires to $0$ at the cross-section turns those gates into fixed wiring. By monotonicity, every sub-vector of a reachable weight-$\le 4$ cross-section state must be routed into the four designated outputs.

## Six-Wire Finite Lemma

Label the four roots $0, 1, 2, 3$ and the two doubles $4, 5$. Choose one two-point witness per double, with the first owned by root $0$ and the second by root $0$ or $1$. All of the following masks must be routed into the same set of four outputs:

* The four single-root masks (whose final images occupy exactly three distinct positions), and the all-four-roots mask.
* Each double together with its owner root and any two other roots.
* Both doubles together with their owner root(s).

Taking unions of witnesses and root representatives shows each mask is reachable or dominated by a reachable weight-$\le 4$ state. If the two-point witnesses overlap, we also include the masks lighting both doubles, their common root, and any one other root.

[selector42.js](selector42.js) enumerates all comparator sequences of length $0$ through $5$ ($15$ gate choices per step, allowing repeats). Routing OR to the larger wire index is lossless because subsequent wire labels can be permuted and output positions are arbitrary; the image of the all-four-roots mask fixes the target set. Results:

| Owners | Extra condition | Length $< 5$ | Length $5$ |
|---|---|---:|---:|
| Distinct | None | 0 | 0 |
| Same | Overlapping witnesses | 0 | 0 |
| Same | None | 0 | 738 |

None of the 738 length-5 sequences touches the common root $G = 0$. Since witnesses were arbitrary, all witnesses of both doubles belong to the same root $G$, and no witness of one double shares a point with any witness of the other.

**Augmented heavy-wire obstruction.** Suppose there is also a heavy wire $C$ at the cross-section and a root $H \ne G$ such that for every remaining light wire $t \notin \{G, H\}$, the mask

$$
\{G, H, C, t\}
$$

is reachable. Marking all heavy/dead wires except $C$ removes at least $r - 1$ gates, leaving at most $6$ gates on seven wires; then zeroing $C$ still requires the $5$ gates above. Hence the seven-wire sequence inserts exactly one comparison with $C$ (which must exist, since $C$ must reach the four already occupied targets). Labeling AND as $C$ and OR as the opponent writes every seven-wire extension as one of the 738 sequences with a single gate inserted. The script checks all 738 sequences, 3 choices of $H$, 6 insertion positions, and 6 opponents; none packs all four extra masks into the target set.

**Marked saturation.** Because six wires require at least $5$ gates, the suffix contains *exactly* $r$ marked gates. Hence every marked gate kills its AND wire (actual weight $5$). In particular, on any weight-$\le 4$ input, no $1$ can flow from unmarked wires back into marked wires. Lit marked weight-3 wires move inside the marked set along OR, so their weight can only stay $3$. Root $G$ stays on an unmarked OR path (the 5-gate projection never touches $G$); if $G$ is dark at the cross-section, it could only receive a $1$ from a marked weight-4 wire (since $(1, 3)$ is wasted). Therefore, if $G$ is dark at the cross-section and every lit wire has weight at most $3$, then $G$ remains dark at the end.

The independent [column enumerator](selector-independent.py) requires only that all lit bits be packed into some four wires (without constraining the three images of single roots) and directly verifies UNSAT for distinct owners, same owner in $4$ gates, overlapping witnesses in $5$ gates, and the augmented heavy wire in $6$ gates. Because the common root is lit in every base test, the first gate touching it would act as fixed wiring; hence requiring $5$ gates immediately implies no 5-gate solution can touch $G$.

## No Non-$G$ Doubles After Four Roots Stabilize

From the moment the root count first drops to four until the cross-section, the four root groups are fixed. Non-root comparisons keep all two-point witnesses along OR; comparing a double with a root is an *exit*, and cannot use any witness's owner root (or AND stays weight $2$).

If any non-$G$ two-point witness exists after the four roots stabilize, following OR must hit an exit before the cross-section. Take the last exit consuming a non-$G$ witness, owned by $H \ne G$, with remaining roots $J, K$. Every double after this exit up to the cross-section has only $G$-witnesses.

* If the exit uses $J$ or $K$, take that two-point $H$-witness plus one point each from $J$ and $K$. Before the exit, exactly four wires are lit: $H, J, K$, and the double. After the exit, $H, J, K$ remain lit and the unique lit non-root has weight $3$. This invariant holds to the cross-section with the lit non-root having weight $2$ or $3$: at non-root gates it moves alone along OR without gaining weight; at weight $3$ it cannot meet a root; at weight $2$ it has only $G$-witnesses so cannot meet $G$, and meeting $H, J$, or $K$ (already lit) returns AND to weight $3$. Thus at the cross-section $G$ is dark and no weight-4 wire is lit, contradicting marked saturation on a weight-4 input.
* If the exit uses $G$, its AND output is lit on the two-point $H$-witness plus any point of $G$. Following OR, it cannot meet any double (combining a $G$-witness of that double with the two $H$ points lights both wires on four points, contradicting that AND must be dead), nor any root. Hence it reaches the cross-section as a weight-3 wire $C$. Adding a point of $J$ or $K$, or taking a $G$-witness of either cross-section double, yields all four masks of the augmented heavy-wire obstruction, contradiction.

## The Last Root Merge Must Form $G$

The AND output of the $5 \to 4$ root merge is a double whose owner must be $G$. All cross-group pairs are witnesses covering every point of $G$. Following OR, if it reaches the cross-section without exiting, one of its cross-group witnesses overlaps a witness of the other double, violating the six-wire lemma.

Hence it exits through some root $H \ne G$. Its AND output has every cross-group pair plus any point of $H$ as a three-point witness. Following OR, it cannot meet any double (choose a cross-group pair intersecting a $G$-witness of that double, plus an $H$ point: at most four points light both), so it arrives at the cross-section as a weight-3 wire $C$. Adding another root representative or completing an intersecting double witness again realizes all four masks of the augmented heavy-wire obstruction. Contradiction. $\blacksquare$
