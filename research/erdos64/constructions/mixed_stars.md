# Zero-high stars and the components induced by cubic vertices

Let G be a counterexample of minimum order and, subject to that condition, minimum size. Write H for its independent set of high vertices, h for their number, and Lᵢ for the cubic vertices with i high neighbors. Put z=|L₀|, e=|L₂|, D=2h−e, and K=D+z. The projection Q has vertex set H. Each member of L₂ supplies an edge between its high neighbors. The earlier counting identity is ℓ=2h+X+K, where ℓ counts all cubic vertices and X is the total degree excess above four on H. [Profile and packing](high_degree_dispersion.md)

## Promoting zero-high vertices

Choose s vertices of L₀ with two selected L₁ neighbors each and t more vertices of L₀ with three selected L₁ neighbors each. Require the 2s+3t selected neighbors, called arms, to be distinct. Add the s+t centers to Q. For every arm add a projected edge from its center to its unique high neighbor. Delete the arms from the graph induced by L₁ and choose a maximal packing of p vertex-disjoint three-vertex paths there. Add their centers to Q as before. All the old and new edge suppliers are distinct and disjoint from the projected vertices. Every projected cycle therefore lifts to a cycle of twice its length. The new graph has h+s+t+p vertices and e+2s+3t+2p edges. It has deficit D−t. It is 2-degenerate by minimum order of G, since any subgraph with minimum degree three would otherwise lift a dyadic cycle. Thus h+s+t+p≤M(D−t).

Let b be the number of **distinct** vertices of L₁ adjacent to L₀, and g the number of edges between L₀ and L₂. Every L₂ vertex has one cubic neighbor, so at most e−g of them touch L₁. A vertex of L₁ outside both these boundary sets originally had two neighbors in L₁. Deleting the arms destroys at most one additional eligible center per arm because each arm has a neighbor in L₀. All arms themselves are already counted in b. A maximal packing accounts for the remaining eligible centers at five per path. Therefore

\[
 |L_1|+g \le 5p+b+e+2s+3t,\qquad
 |V(G)|+2D+g+3s+2t \le 5M(D-t)+z+b .
\]

Lean verifies the construction from disjoint embedded stars, the loss bound when their arms are removed, and the numerical combination. [Mixed-star projection](../lean/Erdos64MixedStars.lean)

Suppose K=8. The earlier unpromoted estimate excludes D≤4 above order 40. For D=5,6,7, if some zero-high vertex has three L₁ neighbors, promote it and use b≤3z. The resulting upper bounds on host order are 25, 34 and 38, respectively. Thus in these three cases every zero-high vertex has at most two L₁ neighbors. The following counts exclude two more cases or reduce the surviving order range.

| D | z | Boundary calculation | Upper bound on order |
|---:|---:|---|---:|
| 5 | 3 | b≤6, M(5)=8 | 39 |
| 6 | 2 | Both L₀ vertices have at most one L₁ neighbor. Then b≤2 and g≥2, since there is at most one edge between the two L₀ vertices. | 40 |
| 6 | 2 | A center has two arms. If the other has at most one, or its pair overlaps, take s=1 and b≤3. Otherwise take s=2 and b≤4. | 40 |
| 7 | 1 | The sole zero-high vertex has k=0,1,2 neighbors in L₁. Then b=k, g=3−k. For k=2 take s=1. | 49, 51, 50 |

Consequently a counterexample with K=8 has either D=7, z=1 and order at most 51, or D=8, z=0 and order at most 59. The order-40 exclusion rules out all smaller-deficit cases. The D=7 and D=8 bounds use the finite cutoffs M(7)=13 and M(8)=15. [Finite enumerator](high_vertex_density.py) · [Ducoffe–Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)

## How many components can the cubic vertices span?

Let F be the graph induced by all cubic vertices and let c be its number of connected components. Then **c≤h+1**. If any high vertex has degree at least five, **c≤h**.

Partition the components of F into nonempty blocks. If at least two blocks remain, delete one block and also every high vertex all of whose neighbors were deleted. A cubic vertex survives in another block. Its degree stays three, since it can lose neither a cubic neighbor from another component nor an adjacent high vertex. High vertices are independent. If each surviving high vertex kept at least three neighbors, this proper induced subgraph would contradict minimum order. Hence each block has a high vertex with **exactly one or two neighbors outside the block**.

A high vertex witnessing two disjoint blocks must have degree four, with two neighbors in each and none elsewhere. Merge the two blocks and charge the merger to this high vertex. It cannot witness again because all its neighbors now lie in a single block. Each merger pays for one reduction in the block count with a different degree-four high vertex. If merging ends with at least two blocks, their witnesses are distinct and were never charged, so c≤h. If a single block remains, the c−1 mergers used c−1 different degree-four high vertices. This gives c≤h+1 and gives c≤h whenever some high vertex has degree above four. The argument also covers a connected F directly. If there are no cubic vertices the inequality is immediate. Lean verifies the conclusion for the actual connected-component type, including the minimum-order deletion argument. [Cubic component count](../lean/Erdos64CubicComponents.lean)

The cycle rank of F, given by β(F)=|E(F)|−ℓ+c, satisfies

\[
  2\beta(F)=K-2h+2c.
\]

Indeed the sum of degrees in F is 3z+2|L₁|+e. Thus β(F)≤K/2+1 in general and β(F)≤K/2 if X>0. In the remaining K=8 cases with X>0 there are at most four independent cycles in F. For z=0 each component is a path or a cycle, so at most four pure L₁ cycles occur. For z=1 at most three pure cycles occur if the L₀-containing component already contains a cycle.

For a pure L₁ component C, a deletion witness a has at most two neighbors outside C. In particular its degree in Q is at most two. A pure 3-cycle cannot occur, since all three high labels would be different by 4-cycle exclusion. On a pure 5-cycle any witness must occur twice consecutively and have degree four in G. Let R have the high labels as vertices, joining a pair precisely when Q has no simple path between them of length 2, 6, 14, or any larger power of two minus two. Reading the five labels at distance-two increments gives a closed walk in R. The two occurrences of the witness split it into return walks of lengths two and three. Thus the witness itself lies on a triangle of R. A high vertex witnessing two pure components has degree four and degree zero in Q.
