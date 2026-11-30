# Terminal paths in a two-defect graph

Suppose every graph of minimum degree at least three and order below $N$ contains a cycle of length $2^k$ for some $k\ge2$. Let $H$ be a finite simple graph with no such cycle. Assume distinct marked vertices $a,b$ have degree at least two and every other vertex has degree at least three. Write $h=|V(H)|$, and let $P$ be the set of lengths of simple $a$–$b$ paths in $H$.

| Construction on two copies of $H$ | Order required below $N$ | Necessary terminal path lengths |
|---|---:|---|
| Identify both pairs of corresponding marks | $2h-2$ | $p+q=2^k$ |
| Identify one pair and join the other by an edge | $2h-1$ | $p+q+1=2^k$ |
| Join each pair by an edge | $2h$ | $p+q+2=2^k$ |

Each row has its own $p,q\in P$ and exponent $k\ge2$. Repeated lengths are allowed. The construction restores degree at least three at every vertex. If both marks are identified, their copy neighborhoods overlap only in the other mark, so even adjacent marks retain degree at least $2+2-1=3$.

Each dyadic cycle must visit both copies. With two joining edges between copies it uses both joining edges, and deleting these edges leaves one simple terminal path in each copy. With one identification it crosses the joining edge and returns through the identified mark. Without that edge a cycle lies in one copy, since distinct copies otherwise meet at a single vertex. With two identifications a cycle visiting both interiors must pass exactly once through each shared mark, giving one arc from each interior. If $ab$ was already an edge, a cycle using the common edge and another $a$–$b$ path is contained in a single copy. Thus the zero-shift witnesses can be taken with $p,q\ge2$ in the adjacent case. No connectivity hypothesis is needed. The mixed construction forces both an even and an odd simple terminal path, excluding a bipartite $H$ already at $2h-1<N$.

**One-copy tests.** If $a,b$ are nonadjacent and $h<N$, adding $ab$ gives a simple terminal path of length $2^k-1$ upon deleting the new edge from a dyadic cycle. If the open neighborhoods are also disjoint and $h-1<N$, identifying the marks forces a simple terminal path of length exactly $2^j$. The quotient preserves the degrees of all ordinary vertices and the merged mark has degree at least four. More generally the same proof applies when every common neighbor has degree at least four and the union of the two neighborhoods has size at least three. A new cycle through that mark must enter and leave along edges from different original marks, or it was already present in $H$.

There is also a one-defect version of the identification argument. Suppose one nonadjacent mark has degree exactly two, and identify it with the other mark. The absence of a square implies that the two marks have at most one common neighbor. Only that common neighbor can lose a degree, and at least one new neighbor raises the degree of the merged vertex to three. The quotient has order $h-1$. A cycle of length $m$ missing from the original graph lifts to a simple terminal path of length exactly $m$. The independently checked one-defect bound through 37 therefore forces a terminal path of length **4, 8 or 16 through order 38**. [Lean proof of identification](../lean/Erdos64TerminalIdentification.lean) · [One-defect census](marked_paths.md)

The two-copy argument also permits different auxiliary graphs as the two pieces, or a ring of $r\ge2$ disjoint copies. With $s$ of the $r$ interfaces joined by edges and the rest identified, the order is $rh-r+s$. If it is below $N$, a cycle passing between pieces follows the entire ring, giving $p_1+\cdots+p_r+s=2^k$ with every $p_i\in P$. For $r=2$ the shared-edge case is handled above.

Lean verifies the three rows, the mixed-parity consequence, the edge-addition test and the cycle-to-path identification argument. The extension to rings of more than two copies is a graph argument. [Two-copy Lean proofs](../lean/Erdos64TerminalSpectrum.lean) · [One-copy identification](../lean/Erdos64TerminalIdentification.lean)

The pinned kernel also checks the finite specializations directly from the order-21 one-defect certificate. In a putative two-defect counterexample through order 21, each nonneighbor of a mark other than the mark itself is joined to it by a simple path of length 3, 7 or 15, and conversely. Through order 22 the two nonadjacent true marks must be joined by a simple path of length 4, 8 or 16. [Finite Lean corollaries](../lean/Erdos64FiniteTerminalPaths.lean) · [Staged project reduction and standalone one-defect proof](marked_saturation/README.md)
