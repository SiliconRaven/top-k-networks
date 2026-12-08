# Minimum Comparator Count for Ordered Top-3 and Minimum Depth for 14 Inputs

**Result.** Consider a fixed-wiring network of two-input comparators that outputs the three largest values in descending order on three designated output wires, with no requirement on the remaining outputs. For every integer $n \ge 3$, the minimum number of comparators is

$$
T_3(n) = 2n - 5 + \lceil \log_2 n \rceil.
$$

For $n = 14$, this value is **27**. Even without limiting the total number of comparators, the network depth must be at least **7**, and the same construction attains both bounds simultaneously. The [Lean proof](Top3.lean) certifies the gate count, depth, absence of within-layer wire conflicts, and output correctness on every decidable total preorder for this 14-input network. The two optimality lower bounds below are paper proofs produced by **GPT6.2astra**; they have not undergone human peer review or Lean formalization, and no claim of priority is made.

For engineering comparison, starting from a [14-input, 51-gate full sorting network](https://bertdobbelaere.github.io/sorting_networks.html#N14L51D10), tracing dependencies backward from the top three outputs, deleting comparators that cannot affect them, and scheduling each remaining gate as early as possible yields 36 gates and depth 8. The dedicated network saves 9 gates (25%) and one parallel layer. Cost is measured solely in comparators and parallel layers; hardware or CPU latency has not been benchmarked.

[Tomar's preprint on selection networks](https://www.mefyi.com/papers/selection-networks-three-four-largest/) studies the unordered variant in which the three largest values may appear in any order on the three designated outputs; for $n = 14$, that bound is 26 gates. Section 3 of [that preprint](https://www.mefyi.com/papers/selection-networks-three-four-largest/selection-networks-three-four-largest.pdf) presents Yao's same-round loser method, which we adapt here for the ordered construction. For terminology on maximum and runner-up paths, see also [Tomar's merged draft §2–3](https://aixiv.online/pdf/2611.01238).

## Comparator Count

**Ordered top-2.** For $r \ge 2$, the minimum is $2r - 3$ gates. Find the maximum with $r - 1$ gates, then find the maximum of the $r - 1$ losers with $r - 2$ gates to obtain the runner-up.

For the lower bound, color a wire *red* at any point if it can carry the overall maximum on some distinct-value input. Initially there are $r$ red wires; at the end there is only $1$. Exactly $r - 1$ gates compare two red inputs. Each red-red gate merges two disjoint initial candidate sets into one red max output and one non-red min output. That min output can carry the second-largest value: placing the two largest inputs in the two merged sets forces them to meet for the first time at this gate. Count the non-red wires that can carry the second-largest value. This count starts at $0$ and ends at $1$; every red-red gate increases it by $1$, and every other gate decreases it by at most $1$ (in particular, when two non-red inputs compare, the second-largest value must exit on the max output). Hence at least $r - 2$ additional gates are required.

**Lower bound for ordered top-3.** Tracing backward from the maximum output reaches all $n$ inputs, so some input has a maximum path of length at least $H = \lceil \log_2 n \rceil$. Fixing that input to be the maximum and deleting all gates along its path (wiring each other input directly to the min output) leaves an ordered top-2 network on $n - 1$ inputs. Therefore the total gate count is at least $H + 2(n - 1) - 3$.

**Matching construction.** Run $H$ rounds of pairwise comparisons advancing winners (giving a bye when the count is odd), using $n - 1$ gates total. This yields the overall maximum. At most one loser from any single round can belong to the top 3; otherwise those two losers together with their two distinct winners would force four elements into the top 3. Hence it suffices to retain only the maximum loser of each round, using $n - 1 - H$ gates total. Finally, compute the ordered top-2 of these $H$ round leaders using $2H - 3$ gates. Summing the three terms gives $2n - 5 + H$. Correctness follows from distinct inputs by breaking ties arbitrarily and ignoring the tie-breaking order at the end.

## Size-Independent Depth Lower Bound

Let $D$ be the depth of any ordered top-3 network on $n \ge 3$ inputs. Follow the directed wiring of the circuit: any path from an input to the third-place output counts as a *structural path*, regardless of whether data can actually traverse it. Expanding backward from the third-place output, each gate has two inputs, so there are at most $2^D$ structural paths in total. We prove that for $n = 14$ at least **66** distinct structural paths are required, even with arbitrarily many comparators and single-wire bypasses.

### Champion tree and representative tree

The red wires (wires that can carry the maximum) form a tree directed toward the champion output. Contracting unary nodes yields a full binary tree. Fix a champion input $x$ and let $d_x = d$ be the number of branching (red-red) gates on its path to the root. For each such gate $v$, let $A_v$ be the leaf set of the child containing $x$, and $B_v$ the leaf set of the other child. The sets $B_v$ are pairwise disjoint and partition the remaining inputs. Choose one representative $y_v \in B_v$ for each $v$.

Delete the champion's fixed path and let each representative run as the maximum of the remaining network, tracking the paths from these $d$ representatives to the original second-place output. Once two paths meet they share the rest of the route, so contracting unary nodes produces a full binary tree with $d$ leaves and $d - 1$ merge gates. Let $e_v$ be the number of merge gates traversed by $y_v$. By Kraft's equality,

$$
\sum_v 2^{-e_v} = 1, \qquad \sum_v e_v \ge 3d - 4,
$$

where the second inequality uses $2^{-l} \ge (3 - l)/4$ for all integers $l \ge 0$.

Restore the champion's path. When a representative runs as the second-largest input, it wins along its original red path until it first loses to the champion precisely at gate $v$. Let $e_v^+(x)$ be the number of representative-tree merge gates encountered strictly after $v$. Since gate $v$ was deleted, every merge gate of the representative tree lies strictly before or strictly after $v$.

**Each merge gate deducts at most one term.** A merge gate contributes to $e_v$ for every representative passing through it. Any representative that has not yet reached its own champion gate $v$ is still inside its red subtree $B_v$ and exits the merge via the max output of the original red tree. Two representatives that have not yet met their champion gates cannot meet at the same merge gate because their red subtrees are disjoint. Thus at most $d - 1$ pairs $(v, \text{merge})$ occur before their respective champion gates, yielding

$$
\sum_{v \text{ on } x\text{'s path}} e_v^+(x) \ge 2d_x - 3.
$$

### Splicing the third-place suffixes onto each subtree

Fix $v$ and $x$. For each merge gate counted in $e_v^+(x)$, choose a representative arriving from the other side as the second-largest input and let $y_v$ be the third-largest input. With the champion deleted, these two meet for the first time at the chosen merge gate (each previously follows its max path, and two such paths never separate once they meet). Selecting a later merge gate causes the third-largest input to take the max output at the earlier merge gate instead of the min output, so the routes differ. Restoring the champion's gates yields $e_v^+(x)$ distinct structural continuations from the min output of $v$ to the third-place output.

Let $V_v = A_v \cup B_v$. For each gate $v$ independently, choose a champion $x \in V_v$ maximizing $e_v^+(x)$. From **any** input in $V_v$, follow the red max path to $v$, turn onto the min output of $v$, and splice any of the $e_v^+(x)$ continuations. Because we are counting structural paths, spliced paths need not be data-realizable. Paths from different gates $v$ are distinct because the first gate at which they exit via a min output differs. Therefore

$$
2^D \ge \sum_v |V_v| \max_{x \in V_v} e_v^+(x)
    \ge \sum_x \sum_{v \text{ on } x\text{'s path}} e_v^+(x)
    \ge 2 \sum_x d_x - 3n.
$$

### Substituting $n = 14$

The champion tree is a full binary tree, so $\sum_x 2^{-d_x} = 1$. Using $2^{-l} \ge (5 - l)/16$ for all integers $l \ge 0$ gives $\sum_x d_x \ge 5n - 16 = 54$. Hence $2^D \ge 108 - 42 = 66 > 64$, forcing $D \ge 7$. The same argument together with the same construction also establishes minimum depth 7 for $n = 15$ and $n = 16$.

## Generator and Verification

The [generator and Boolean checker](top3.py) require only the Python standard library. Running `python sorting/top3.py 14` outputs the 27-gate, 7-layer network with 0-based wires where each gate sends the smaller value to the smaller wire index; wires 13, 12, and 11 hold the 1st, 2nd, and 3rd largest values, respectively. The script checks all 470 Boolean inputs of Hamming weight 0 through 3 and verifies that each layer is conflict-free; inputs of weight $\ge 4$ follow by monotonicity. This finite check verifies the construction and is not used in the lower-bound proofs.
