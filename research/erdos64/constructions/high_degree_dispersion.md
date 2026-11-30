# Cubic vertices with no high neighbors

In a counterexample minimized first in order and then in size, let h be the number of high vertices (degree at least four). Let Lᵢ count cubic vertices with i high neighbors. Write Q for the graph on the high vertices supplied by the L₂ vertices, D=2h−|E(Q)|, and X=Σ(deg(v)−4) over the high vertices. Then

\[
X+2D=L_1\le \min(3,h)L_0+3\binom h2.
\]

In particular, for fixed h≥1, increasing high-degree excess X forces at least (X+2D−3 binom(h,2))/min(3,h) cubic vertices with no high neighbor. For h=1 and high vertex of degree d, at least d cubic vertices have no high neighbor, and the graph has at least 2d cubic vertices in total. This estimate uses only exclusion of 4- and 8-cycles once the high vertices are independent and every cubic vertex has a cubic neighbor. [Degree profile and its hypotheses](high_surplus.md)

The high vertices have 4h+X incident edges. Counting them at their cubic endpoints gives L₁+2|E(Q)|=4h+X, proving the identity. A vertex counted by L₁ has two cubic neighbors. If either neighbor has no high neighbor, charge the vertex to one such neighbor. Each charged vertex of type L₀ has at most three neighbors. Its neighboring L₁ vertices also have distinct high neighbors, since coincidence would close a 4-cycle. Thus at most min(3,h)L₀ vertices of type L₁ are accounted for this way.

Delete the high vertices and the L₀ vertices. The graph left behind, F, has maximum degree two. Every uncharged L₁ vertex x still has two neighbors u,v in F and determines the three-vertex path u,x,v. Choose one high neighbor a of u and one high neighbor b of v. They are different by 4-cycle exclusion. Assign the path to the unordered pair {a,b}. Two vertex-disjoint paths assigned the same pair would give two internally disjoint a–b paths of length four, hence an 8-cycle. All paths assigned a fixed pair therefore lie in one path or cycle of F and intersect pairwise.

A path component has at most three pairwise intersecting three-vertex windows with distinct centers. This also holds for a cycle of length at least six. Number the positions relative to one center as −2,−1,0,1,2. No center outside these positions can meet its window. Positions −2 and 1 have disjoint windows, as do −1 and 2, leaving at most three centers. A 3-cycle already has at most three centers, and F cannot contain a 4-cycle.

On a 5-cycle of F every vertex has two cubic neighbors and exactly one high neighbor. Color each vertex by that high neighbor. Connecting positions at distance two around the 5-cycle gives another 5-cycle with a proper coloring, since equal colors at distance two would create a 4-cycle in G. Any two colors cover at most four vertices of this odd cycle and span at most three edges. Each window assigned their pair gives a different edge. This proves the bound of three windows for every high pair and completes the count.

The same windows also bound the degree of each individual high vertex a. Let qₐ=deg_Q(a). Exactly dₐ−qₐ of its cubic neighbors have a as their only high neighbor. Count both low edges from each of those neighbors u, oriented from u to the next cubic vertex x. At most L₀ such incidences end in L₀, since a vertex x has at most one neighbor in N(a) by 4-cycle exclusion. At most |E(Q)| end in L₂, whose vertices have only one low neighbor. In every remaining incidence x has a unique other cubic neighbor y. At most 3L₀ of these have y in L₀. All others give a window assigned to {a,b} for some high neighbor b of y. Distinct such incidences have distinct centers, again because x has at most one neighbor in N(a). There are at most three windows per pair, so

\[
2(d_a-q_a)\le |E(Q)|+4L_0+3(h-1).
\]

Thus a bounded value of D+L₀ bounds each dₐ by a linear function of h, even when the total high-degree excess is quadratic in h.

## Eight additional cubic vertices beyond the high-degree excess

Every minimum-order, minimum-edge counterexample satisfies **ℓ ≥ 2h+X+8**, equivalently **|E(G)| ≤ 2|V(G)|−h−4**. A prior excess-sensitive argument gives ℓ ≥ 2h+X+4. The finite inputs below are the published exclusion of all graphs through order 40 and a small census of 2-degenerate graphs. [Prior excess-sensitive bound](https://github.com/ZackaryLoevseth/Erd-s-Problem-64/blob/main/proofs/minimal-counterexample-excess-theorem.md) · [Ducoffe–Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)

Let M(D) be the maximum order of a nonempty dyadic-cycle-free 2-degenerate graph with 2|V|−|E|≤D. The enumerator gives the following five cutoffs. It starts at one vertex, adds vertices with zero, one or two earlier neighbors, and rejects children with a dyadic cycle or deficit above the cutoff. The deficit never decreases. The first empty level rules out all later levels. [Enumerator](high_vertex_density.py)

| D | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|
| M(D) | 1 | 3 | 5 | 8 | 10 |

In the graph induced by the L₁ vertices, choose a maximal collection of p pairwise vertex-disjoint three-vertex paths. This graph has maximum degree two. A vertex x whose two cubic neighbors are both L₁ is the center of such a path. By maximality its path meets a chosen path, so x is within distance two of the chosen center. A radius-two ball in a graph of maximum degree two contains at most five vertices. Of the other L₁ vertices, at most 3L₀ have an L₀ neighbor and at most e=|E(Q)| have an L₂ neighbor, since every L₂ vertex has exactly one cubic neighbor. Hence L₁≤5p+3L₀+e.

For each selected path u,x,v, add its center x to Q and join x to the unique high neighbor of u and to the unique high neighbor of v. The two high vertices are distinct by 4-cycle exclusion. These new edges have distinct L₁ suppliers u,v, disjoint from all centers and from the L₂ suppliers of the old edges. Thus every cycle in the augmented graph lifts to twice its length in G. Adding p vertices of degree two preserves 2-degeneracy and the deficit D. It follows that h+p≤M(D). Taken together the counts give

\[
 |V(G)|=h+e+L_1+L_0\le 5M(D)+4L_0-2D.
\]

The identity ℓ=2h+X+D+L₀ and the parity of the degree sum 3ℓ+4h+X show that D+L₀ is even. If it were at most six and h>0, then 2≤D≤6 and L₀≤6−D. The displayed inequality gives respective order bounds **17, 21, 25, 34 and 38** for D=2,3,4,5,6. All are at most 40. When h=0, D=0 and L₀=|V(G)|, with the same contradiction. Thus D+L₀≥8. Lean verifies all five finite cutoffs and the deduction for order above 38 under the stated minimal-counterexample conditions. The published order-40 result supplies this order hypothesis. [Kernel-checked order cutoffs](../lean/Erdos64SparseProfile.lean) · [Excess-sensitive Lean theorem](../lean/Erdos64HighDispersion.lean) · [Packing](../lean/Erdos64TriplePacking.lean) · [Disjoint endpoints](../lean/Erdos64PackedProjection.lean) · [Cycle lift and edge count](../lean/Erdos64HighTriples.lean)

The same order bound gives a stronger conclusion at larger host orders. Running the enumerator with cutoff eight gives M(7)=13 and M(8)=15. If D+L₀≤8, its largest possible host order is 59. Hence at order at least 60 the excess-sensitive bound strengthens to ℓ≥2h+X+10. Lean verifies this implication. The two additional numerical inputs come from the separate enumeration.

Run the full cutoff-six enumeration from this directory. Its printed breakdown by exact deficit also gives the four preceding cutoffs.

```sh
python3 high_vertex_density.py 6
```
