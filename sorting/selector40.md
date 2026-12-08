# Four-Root Output Case for Unordered Four-Selection

**Lemma.** For $n \ge 6$, any unordered four-selection network in which each of the four designated outputs can be lit by some single-$1$ input requires at least $3n - 10$ comparators. See [selection.md](selection.md) for the weight budget and the proof that six-input four-selection requires at least 8 gates.

The *weight* of a wire is the minimum Hamming weight of an input that lights it, capped at $5$; its *level* is $\lceil \log_2 w \rceil$. A comparator with input weights $a \le b$ gives OR weight $a$ and AND weight $c$ with $b \le c \le \min(a + b, 5)$. If the sum of levels does not increase by $1$, the gate is *wasted*. Assuming length $3n - 11$, the budget argument shows there is a unique waste, which eliminates the last weight-2 or weight-3 wire via $(1, 3) \to (1, 4)$. No weight-2 or weight-3 wire can appear afterward, or clearing it would require another waste. Shorter lengths are already ruled out by the same budget.

## Six-Wire Cross-Section

The number of wires of weight $\le 2$ drops from $n$ to $4$ by at most $1$ per gate. Choose a cross-section with exactly six such wires: $k$ of weight $2$, $6 - k$ of weight $1$, and $r$ of weight $3$ or $4$. At most

$$
3(n - 4) - [k + 2r + 3(n - 6 - r)] + 1 = 7 - k + r
$$

comparators remain.

Restricting attention to cross-section vectors supported on these six wires removes at least $r$ comparators. Mark all remaining wires; a comparator with one marked input sends the mark to AND, and one with two marked inputs keeps both outputs marked. Marked wires stay $0$ on these test vectors, so every marked comparator reduces to fixed wire relabeling. In the original network, marked wires always have weight $\ge 3$. The number of marked wires of weight $< 5$ drops from $r$ to $0$ by at most $1$ per marked comparator (with two marked inputs, OR keeps the smaller weight), proving the deduction.

Call weight-1 wires *roots*. Every single-$1$ input lights exactly one root, so roots partition the input points. A two-point input lighting a weight-2 wire is called a *witness*. Both points must belong to the same root (otherwise monotonicity would light at least three wires); call that root the witness's *owner*.

If $k = 0$ or $k = 1$, prepend $k$ comparators to the projected suffix comparing each weight-2 wire with its chosen owner root (sending OR to the root). Every weight-4 pattern produced by these $k$ comparators is reachable at the cross-section: take the witness for any lit weight-2 wire and single representatives for independently lit roots. By monotonicity and weight conservation, exactly the desired four wires are lit. This yields a six-input four-selection network of at most 7 comparators (up to relabeling), contradiction.

If $k = 2$ and the two weight-2 wires have witnesses sharing an input point, we reach the same contradiction. Both witnesses belong to the same root, and their union has three points lighting that root and both weight-2 wires. Prepend two comparators comparing each weight-2 wire in turn with that root (OR always to the root). On weight-4 inputs, the cases with two, one, or zero lit weight-2 wires are all realizable by the same union argument, again giving $\le 7$ gates, contradiction.

## When the Number of Roots First Drops to Four

The number of roots decreases only at root-root gates, where OR receives the union of the two groups. After the last such gate, the four root groups remain fixed along their OR paths; label them by four colors. At this moment there must be at least two weight-2 wires, otherwise an earlier cross-section had at least five roots and exactly six wires of weight $\le 2$, contradicting the previous section (a root-root gate turns $(1,1)$ into $(1,2)$, preserving the count of light wires).

Afterward, whenever two non-roots compare, follow any weight-2 wire along OR: all of its two-point witnesses are preserved and its weight remains $2$. A weight-2 wire loses weight $2$ along this path only when comparing with a root, called an **exit**. The AND output of an exit has weight $3$ (only the unique $(1, 3) \to (1, 4)$ waste has zero level gain). The root used by an exit cannot be the owner of any witness of that wire, or AND would still have a two-point witness.

Starting from any weight-2 wire, follow OR at non-root comparisons and AND at root comparisons until reaching weight $5$, recording the colors of all roots encountered. If the wire has a witness of color $X$, the path must record all three colors other than $X$. Otherwise, take that witness plus one point from each of the two other colors, omitting an unrecorded color $Y \ne X$: on this weight-4 input, the starting wire and every recorded root are lit, so the path stays lit all the way to weight $5$, contradiction.

This path alternates between weights $2$ and $3$. Only the unique waste moves it from $3$ to $4$, so every such path passes through that waste. Afterward it stays weight $4$ along OR until meeting a root to become weight $5$. Let $C$ and $D$ be the colors of these last two root comparisons, and let $B$ be the color used by the **last exit**. After the last exit, no weight-2 wires remain anywhere in the network, so the three-color condition forces $B, C, D$ to be pairwise distinct and all two-point witnesses of the last exit to have the fourth color $A$.

## Every Exit Can Only Consume Color-$A$ Witnesses

Otherwise, choose the last exit having a witness of color $X \ne A$. All later exits have only color-$A$ witnesses and thus cannot use root $A$; also $C, D \ne A$. The three-color condition forces this exit to use root $A$.

Its AND output is lit on this color-$X$ witness plus any point of $A$. Following OR, it cannot meet any weight-2 wire: every remaining weight-2 wire has only color-$A$ witnesses (else following OR to a later exit would give a non-$A$ witness), and combining any color-$A$ witness with the two $X$ points would light both wires on a weight-4 input, whereas a $(2, 3)$ gate must increase level and send AND to weight $5$, contradiction. Hence this path stays weight $3$ along non-root OR gates until the waste, encountering only roots $A, C, D$. By the three-color condition, $X = B$.

Take a color-$A$ witness of the last exit together with those two color-$B$ points. This weight-4 input lights both the earlier weight-3 path and the AND output of the last exit. The two paths occupy distinct wires at the last exit (since the earlier path cannot enter a $(1, 2)$ gate) yet must merge before the unique waste, remaining lit until they meet. Their first meeting compares two weight-3 wires whose AND output must have weight $5$, contradiction.

Thus after the root count first drops to four, every two-point witness has color $A$.

## The Double Wire Created by the Last Root Merge

This merge must form root $A$. Its AND wire $L$ is lit by every cross-group pair from the two merged subgroups, so its witnesses cover every point of $A$. Follow $L$ along OR to preserve all of these witnesses until $L$'s exit.

If there are exactly two weight-2 wires at some point before $L$'s exit, then any witness of the other double shares an input point with some cross-group witness of $L$, contradicting the six-wire cross-section lemma.

Otherwise $L$'s exit occurs strictly before the last exit. Its AND path cannot meet any weight-2 wire before the waste: taking any witness of that weight-2 wire, a cross-group witness of $L$ sharing one point with it, and one point of $L$'s exit color gives at most four points lighting both wires. By the three-color condition, $L$'s exit must also use $B$. Picking a cross-group witness sharing one point with a color-$A$ witness of the last exit and adding one $B$ point lights both weight-3 paths simultaneously, yielding a contradiction at their first meeting. $\blacksquare$
