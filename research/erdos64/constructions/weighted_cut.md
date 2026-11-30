# A weighted cut condition for minimum-order counterexamples

Take any nonempty set of vertices S in a smallest counterexample to the Erdős–Gyárfás conjecture. Count the vertices outside S with at least three neighbors in S (a) and the ones with exactly two (d). Then

\[
2a+d+2\le 2|S|.
\]

An outside vertex with two neighbors therefore constrains the cut even though it cannot supply a triple. The result holds in nonbipartite graphs and at every order. [Lean theorem](../lean/Erdos64WeightedNeighbors.lean) · [Full conjecture reduction](https://github.com/lefttosolve2/open-math-agents/pull/132953)

Choose three neighbors from each of the a vertices, and both neighbors from each of the d vertices. A triple has four choices, selecting either no edge or one of its three pairs. A two-neighbor vertex has two choices, selecting its pair or leaving it unused. Each pair will become an edge of a graph on S.

Fix one exceptional vertex of S. At each other vertex, impose the vanishing over the two-element field of the sum of the individual selected incidences and the sum of their pairwise products. A selected degree j gives j + binom(j,2) modulo two. Degrees one and two both give one. If 2a+d exceeds 2(|S|−1), the total number of binary variables exceeds the sum of the degrees of these equations. Chevalley–Warning gives a second solution besides the all-zero choice. The Lean proof implements the same degree budget by doubling the incidence structure and sharing a constrained auxiliary neighbor between the two copies of each two-neighbor vertex. [Polynomial selection](../lean/Erdos64MixedMarks.lean)

A repeated pair gives a 4-cycle in the original graph. Otherwise, remove isolated vertices and any exceptional leaf. A remaining degree-two vertex can be joined to its counterpart in a second copy by a bridge. The resulting smaller graph has minimum degree three. Its cycles stay within one copy, and inserting the distinct suppliers doubles their lengths in the original graph. Minimality rules this out. [Weighted reduction](../lean/Erdos64WeightedCut.lean)

One application concerns a vertex whose deletion makes the graph bipartite. The deletion must be connected with a perfect matching, and the deleted vertex must have at least four cubic neighbors on each side. [Proof](weighted_apex.md)
