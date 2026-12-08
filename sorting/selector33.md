# Three-Root, Three-Double Case for Unordered Four-Selection

This document uses the terminology and cross-section projection of [selection.md](selection.md). Assume an unordered four-selection network of length $3n - 11$ terminates with three roots and one double, has zero waste throughout, and reaches a cross-section with exactly three roots and three doubles. No root-root merge occurs after this cross-section; the three roots follow OR with fixed single-point groups.

## Finite Lemma

Label the three roots $A, B, C$ and the three doubles $U, V, W$ with bit values $1, 2, 4, 8, 16, 32$; an optional retained heavy wire has bit value $64$. Choose one two-point witness per double and encode their owners by $0, 1, 2$. The base tests consist of all three roots plus any one double, and any two doubles together with their owner roots. Taking unions of witnesses and root representatives uses at most four points, so all base tests must succeed (all lit bits land in the same four fixed output positions).

Every row in the table below is unsatisfiable; the middle column lists extra masks added to the base tests, and retaining a heavy wire increases the budget by $1$.

| Owners | Extra masks | Max gates |
|---|---|---:|
| `000` | None | 3 |
| `001` | None | 3 |
| `012` | None | 4 |
| `000` | 27, 29, 43, 45 | 4 |
| `001` | 27, 29 | 4 |
| `001` | 45, 53 | 4 |
| `000` | 71, 75, 83, 99 | 5 |
| `001` | 71, 75, 83, 99 | 5 |
| `001` | 71, 77, 85 | 5 |

The [checker](selector-independent.py) numbers the test rows and represents each wire by the bitset of tests in which it is $1$. It explores pairwise AND/OR replacements up to arbitrary wire relabeling, omitting zero columns and redundant gates, succeeding once at most four nonzero columns remain, and pruning when more than $\text{budget} + 4$ nonzero columns remain. States are deduplicated by sorting columns.

The six-wire projection budget is $4$ gates. Since `012` is impossible, the base tests must have a repeated owner root, call it $A$. Root $A$ is lit in every base test, so none of the four projected gates can touch $A$ (otherwise the first gate touching $A$ acts as fixed wiring, reducing to $3$ gates). **In the actual suffix, $A$ can receive signals only from originally marked heavy wires via deleted gates.** The marked-gate budget is saturated, so every marked gate kills AND. Within marked wires, OR never increases weight, and no root can compare with a weight-3 wire. In particular, if a weight-4 input leaves $A$ dark at the cross-section and every lit weight-4 wire has a weight-$\le 4$ input lighting it simultaneously with $A$, then $A$ stays dark to the end (co-lit witnesses are preserved along marked OR and $A$'s OR, preventing weight-4 wires from comparing with $A$), contradicting that four $1$s must fill all four outputs.

This holds for every witness choice. In particular, if another root $B$ can also be chosen as a repeated owner, then every reachable weight-4 pattern supported on the six light wires must light $B$.

## Witness Coverage

Say a double *has color $X$* if it has a two-point witness in group $X$ (a double may have multiple colors). If two doubles share an $A$-witness point, at most three points light $A$ and both doubles; adding a $B$ or $C$ point gives masks such as $27, 29$. Hence in `001`, $U$ and $V$ have disjoint $A$-witnesses; in `000`, no double can have $A$-witnesses intersecting both other doubles (by $27, 29, 43, 45$).

At most two colors appear across $\{U, V, W\}$. Otherwise, since `012` is impossible, Hall's condition on three sets forces two doubles to have only one color $A$ and the third to have both $B$ and $C$. Choosing $B$ for the third gives `001`, while combining its $C$-witness with the $A$-witnesses of $U, V$ gives $45, 53$, contradiction.

Call pairs of points from the two merged subgroups of a root's last merge *cross-group pairs*. They cover the entire group and light the merge's AND double. Non-root comparisons preserve double witnesses along OR; comparing with a root is an *exit*, which cannot use a root of any color present on that double (else AND stays weight $2$, wasted) and sends AND to weight $3$.

Record a heavy-wire obstruction: suppose a weight-3 wire $H$ at the cross-section has all three-point witnesses of the form (cross-$A$ pair) $\times X$ or (cross-$X$ pair) $\times A$, where $X \in \{B, C\}$. Then $H$ can be lit simultaneously with any $A$-double or $X$-double (picking an intersecting pair and completing the double's witness) and with all three roots (adding a point of the third color). Thus `000` violates row 7 (up to swapping $B, C$), and `001` violates row 8 when $X = B$ or row 9 when $X = C$. Only these co-lighting relations are used, so smaller witness families suffice whenever they intersect the required doubles.

It is equally contradictory if all of $H$'s witnesses arrive at the cross-section absorbed on a double having the third color (distinct from $A, X$). Label that color $B$ and set $X = C$. If the other two doubles both have color $A$, we get `001` plus $45, 53$. Otherwise, one of them has color $B$ and the other has color $A$ (since two doubles have color $A$). Taking the absorbing wire and the other $B$-wire makes $B$ a repeated owner, yet $C$, $A$, the absorbing wire, and the $A$-double form a reachable weight-4 pattern with $B$ dark, contradiction.

## The Last Root Merge

After the root count drops from $4$ to $3$, follow the newly created double along non-root OR gates. If it hits an exit, let $P$ be the merged root and $Q$ the exit root. Its AND output carries every cross-$P$ pair plus any point of $Q$. Follow this wire to the cross-section via OR at non-root gates and AND at root gates. All these three-point witnesses are preserved: at weight $3$ it cannot meet a root nor any $P$- or $Q$-colored double (an overlapping witness lights both within four points, whereas AND must be dead), so it can return to weight $2$ only by absorbing a double of the third color; non-root OR preserves that color, so any subsequent exit uses $P$ or $Q$, preserving the three-point witnesses and returning to weight $3$.

If $P = A$ or $Q = A$, one of the two obstructions above gives an immediate contradiction. If $P = A$ and the wire never exits, it reaches the cross-section covering all points of $A$; since at least one other double has color $A$, choosing a non-$A$ color for the third (if any) or all three as $A$ gives an overlapping-witness contradiction.

Hence the last merged root is $X \ne A$; let $Y$ be the other non-$A$ root, and denote the tracked wire by $L$. Before its first exit, $L$ carries all cross-$X$ pairs; its first exit (if any) must use $Y$; afterward $L$ carries all cross-$X$ pairs plus any $Y$ point, and whenever $L$ is a double it has color $A$. Call any double other than $L$ with a non-$A$ witness an *external wire*.

## Eliminating External Wires

We prove that no external wire exists at any point from when three roots stabilize until the cross-section. If any double exits through $A$ in this interval, start right after the last such exit; otherwise start when three roots stabilize.

Suppose an external wire $T$ exists in this interval. We can light $\{X, Y, L, T\}$ with four points: if $T$ has an $X$-witness, take a cross-$X$ pair sharing a point with it plus a $Y$ point (note $T$'s witness cannot itself be a cross-$X$ pair, or two or three points would light three or four wires); if $T$ has a $Y$-witness, take any cross-$X$ pair plus that $Y$-witness. This also works if $L$ has already exited. Root $A$ is dark.

Track this weight-4 input to the cross-section. $X, Y, L$ remain lit with $\mathrm{w}(L) \le 3$; while $A$ is dark, there is exactly one other lit wire $Z$. Maintain the invariant that whenever $\mathrm{w}(Z) = 4$, wire $Z$ has a weight-$\le 4$ co-lit witness with $A$ (vacuous initially). A single lit wire moving along non-root OR keeps or lowers weight and retains co-lit witnesses; a double exiting at a lit root leaves a weight-3 wire. A new lit weight-4 wire can arise only when two lit doubles compare, one of which must be $L$. If either has color $A$, combining that witness with any witness of the other supplies a co-lit witness with $A$ for AND. If neither has color $A$, then $L$ is before its first exit: if $Z$ has color $X$, an intersecting cross-$X$ pair gives $\mathrm{w}(\text{AND}) \le 3$; otherwise $\text{OR}(L, Z)$ acquires both $X$ and $Y$, so it can neither exit through $Y$ nor survive to the cross-section (where color $A$ also appears, violating the two-color limit). Since weight-3 wires and co-lit weight-4 wires cannot light $A$ and no double exits through $A$ in this interval, $A$ stays dark at the cross-section, contradicting the first section.

Now suppose a last double exit using $A$ actually occurred; its double is not $L$. Pick a non-$A$ witness of it. Its AND output carries that pair plus any point of $A$. Afterward every double other than $L$ has only color $A$, so this weight-3 signal cannot meet them (combine with any $A$-witness). If the pair is in $X$, it intersects a cross-$X$ pair of $L$ too. If in $Y$, only pre-exit $L$ (without color $A$) can absorb it; if $L$ then exits through $Y$, AND retains all of these three-point witnesses and thereafter every double has color $A$.

Thus at the cross-section we get either a weight-3 wire or an $X$-colored $L$ carrying the $Y$-pair plus $A$ points. In the weight-3 case it co-lights with all $A$-doubles (and if an extra $X$-double without color $A$ is needed, that wire must be pre-exit $L$ carrying all cross-$X$ pairs), triggering the heavy-wire obstruction. In the absorbed case, the other two doubles have color $A$, triggering $45, 53$. Contradiction. Hence no exit uses $A$, and no external wire exists anywhere after three roots stabilize.

## The Penultimate Root Merge

Between the $5 \to 4$ merge and the $4 \to 3$ merge, the four root groups are $A$, the two subgroups of $X$, and $Y$. Right after the $4 \to 3$ merge, every double except $L$ has only color $A$. Hence if any non-$A$ double exists in the four-root interval, take the last exit consuming a non-$A$ witness. If it uses $A$, its weight-3 signal (pair plus any $A$ point) cannot meet any remaining double before the merge and triggers the exact same contradiction afterward (a subgroup pair of $X$ still intersects a cross-$X$ pair).

If the exit uses a non-$A$ root, take the witness plus one point from each of the other two non-$A$ roots. Afterward all three non-$A$ roots and one weight-3 wire are lit, with $A$ dark. All later doubles before the merge have only color $A$ and cannot exit through $A$; the single lit non-root stays weight $2$ or $3$ along OR or lit-root exits. The $4 \to 3$ merge then lights $L$, leaving $X, Y, L$ and one weight-2 or weight-3 wire lit with $A$ dark, which feeds directly into the previous section's invariant for a contradiction.

Therefore the $5 \to 4$ merge must form group $A$. Follow its cross-$A$ double along OR. Reaching the cross-section gives an overlapping-witness contradiction. Exiting leaves a weight-3 wire with all cross-$A$ pairs plus any point of the exit group. It cannot meet any $A$-double; the only wire that could absorb it is pre-exit $L$. If the exit group is $X$ or a subgroup of $X$, any point in it pairs into a cross-$X$ pair of $L$, preventing absorption and yielding the heavy-wire obstruction (for a subgroup, a single point suffices to intersect $X$-colored $L$). If the exit group is $Y$, even if absorbed by $L$, exiting through $Y$ restores weight $3$ with the witnesses intact; at the cross-section either the weight-3 or absorption obstruction yields a contradiction. The three-root, three-double case is completely ruled out. $\blacksquare$
