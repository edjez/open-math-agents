# Restrictions from a spanning family of disjoint squares

**Theorem.** Every five-cell expansion of a connected simple cubic base on at most 30 vertices with a spanning family of vertex-disjoint 4-cycles has a cycle of length 4, 8, 16 or 32. The expansion may use arbitrary port assignments and any of the cells of orders 1, 3, 7, 7 and 15. Its order is unrestricted.

The proof also gives two exclusions independent of base order. Three disjoint squares in a chain, with two edges between each consecutive pair, already force a forbidden length. For bases whose square partition has a simple quotient, a triangle in that quotient forces a forbidden length if each of its vertices belongs to at least three quotient triangles. [Five-cell windows and short-theta obstructions](README.md) · [García's cycle projection](https://arxiv.org/html/2609.04686v1#S3)

## Transits through a square

Assume the expanded graph avoids the four lengths. Each base square has one of two patterns. It has order 6 with three singletons and a triangle, or order 14 with a singleton, two triangles, and an asymmetric seven-cell. In the latter case the seven-cell uses its transit of minimum 4 on the square, so its marked port is on the edge leaving the square at that corner. Its minimum along a path entering from that exterior edge is 3.

Take two corners of a square connected to exterior edges. Each of the two arcs between them gives an interval by summing the transit intervals of its cells, using the exterior ports at the endpoints. Counting one joining edge per visited cell makes the sum over successive squares equal to the cycle length, including one edge from each square to the next. If a cyclic sequence visits distinct squares and follows one exterior edge between each successive pair, each arc and its internal path can be chosen independently. Their concatenation is a simple cycle. Thus its possible lengths include the sums of the following transit sets. Throughout, \([a,b]\) denotes all integers from \(a\) to \(b\).

| Total cell order on square | Positions of the two corners | Possible transit sets |
| ---: | --- | --- |
| 6 | Adjacent | \(\{2,5,6\}\), \([3,6]\) |
| 6 | Opposite | \([3,5]\), \([4,5]\) |
| 14 | Adjacent | \([3,4]\cup[9,14]\), \([4,6]\cup[9,14]\), \([4,14]\), \([5,14]\) |
| 14 | Opposite | \([5,11]\), \([5,13]\), \([6,11]\), \([6,13]\) |

For the order-6 square, a two-corner arc contributes \([3,4]\) if it contains the triangle and otherwise \(\{2\}\). A three-corner arc contributes \([4,5]\) if it contains the triangle and otherwise \(\{3\}\). An arc using all four corners contributes \([5,6]\). For the order-14 square, its four possible endpoint order pairs are \((1,3),(3,3),(1,7),(3,7)\) in the same order as each row of the table. The singleton and triangle visits are \(\{1\}\) and \([2,3]\). The seven-cell visit is \([3,7]\) as an endpoint and \([4,7]\) as an interior corner. These contributions give the displayed unions. [Independent finite check](square_factor_windows.py) · [Check log](square_factor_windows.log)

## Two edges between disjoint squares

Suppose two vertex-disjoint base squares are joined by at least two edges. The chosen two edges meet distinct corners in each square because the base is cubic.

If both pairs of joined corners are adjacent, the two square edges between these corners and the two joining edges form a third square. That square shares exactly one edge with either original square. Their union is a theta with path lengths \(1,3,3\), which forces a forbidden cycle.

If both pairs are opposite, each crossing arc uses three corners. In an order-6 square there is an arc through the triangle with transit interval \([4,5]\). In an order-14 square there is an arc through its seven-cell with minimum at most 8 and maximum at least 11. Two order-6 squares therefore give a length-8 cycle. If one or both squares have order 14, the stated arcs sum to an interval containing 16.

Now suppose one pair is adjacent and the other opposite. If the adjacent-side square has order 14, its long arc through all four corners has minimum at most 9 and maximum 14. On an opposite-side square of order 6 choose an arc through the triangle, giving \([4,5]\). On an opposite-side square of order 14 choose an arc through the singleton. Its minimum is at most 7 and maximum at least 7. Either choice with the adjacent-side long arc gives length 16. Hence the adjacent-side square has order 6. If the opposite-side square has order 14, an arc through its seven-cell combines with the adjacent-side long arc \([5,6]\) to give length 16. Thus both squares have order 6.

The triangle on the adjacent side must avoid both joined corners. Otherwise its short arc has interval \([3,4]\) and can be combined with a triangle-containing opposite arc \([4,5]\) to make length 8. The triangle on the opposite side must be one of the joined corners. Otherwise one opposite arc consists of singletons and contributes 3, which with the adjacent-side long arc \([5,6]\) also makes length 8.

Consequently a square cannot have two joining edges to each of two other pairwise disjoint squares. Its two pairs of joined corners partition the four corners, so the pairs are both adjacent or both opposite. The triangle would have to avoid both pairs or belong to both pairs, respectively. Each requirement is impossible.

There can be at most two joining edges between any pair of disjoint squares. Among three distinct corners of a square, precisely two of the three pairs are adjacent. Choosing three joining edges would therefore give a pair of joining edges whose endpoints are adjacent on both sides, already excluded above.

## Triangles and 4-cycles among the squares

Suppose the square family spans. Contract each square to one vertex initially retaining all edges between different squares, producing a 4-regular multigraph. A chord of a square would give a diamond in the base, so there are no chords. The doubled edges form a matching by the previous argument, and each endpoint of a doubled edge carries an order-6 square. Let \(H\) be the underlying simple graph obtained by replacing each doubled edge by just one edge. Every vertex of \(H\) has degree 4 except the endpoints of doubled edges, which have degree 3. For any simple cycle of \(H\), one may choose a corresponding joining edge on each of its edges and apply the transit table.

**Triangles.** In any triangle of \(H\), at most one square has order 14. At each order-6 square, the two incidences used by the triangle must enter at opposite corners.

All order-6 transit sets contain 5, and an adjacent order-6 pair also has 6. With three order-6 squares, an adjacent traversal would therefore give \(6+5+5=16\). With just one order-14 square, its transit set includes 9, 10 and 11. If an order-6 traversal is adjacent with set \(\{2,5,6\}\), the two order-6 terms can sum to \(2+5=7\). If its set is \([3,6]\), the other order-6 set has a term in \(\{2,3,4\}\), which combines with 3 for a sum of 5, 6 or 7. In each case the order-14 term brings the sum to 16. Three order-14 squares give \(10+11+11=32\).

For two order-14 squares, first suppose one has a consecutive transit set. Its set contains \([6,11]\). If the minimum \(t\) of the other is at most 5, use the terms \(11-t,t,5\) to make 16. If \(t=6\), both order-14 transit sets contain \([6,11]\), and one can use \(6+6+4\) or \(6+8+2\), according to whether the order-6 square has a 4 or a 2. In the remaining case, both order-14 transit sets are the nonconsecutive sets in the table. If the order-6 square has a 3, use \(4+9+3\). If it has a 2, use \(4+10+2\). Otherwise it has a 4. Use \(3+9+4\) if either order-14 set includes a 3, and use \(6+6+4\) if both are \([4,6]\cup[9,14]\). This proves the assertion.

No triangle of \(H\) contains a doubled edge. An endpoint of a doubled edge has order 6. Holding fixed its incidence towards the third square, at most one of the two joining edges to the other endpoint can be opposite to it. The other one would violate the rule for triangles.

An order-6 square can belong to at most two triangles of \(H\). There are only two opposite pairs among its four exterior incidences, and each pair fixes the other two vertices of the triangle.

**4-cycles.** Every 4-cycle of \(H\) has precisely one order-14 square. To rule out zero, observe that each order-6 transit set contains 4 and 5, except for \(\{2,5,6\}\). If all four are exceptional, choose \(2+2+6+6=16\). If none is exceptional, choose four 4s. In a mixture, choose \(2+4+5+5\), using 2 from an exceptional set and 4 from a different set. With exactly two order-14 squares, choose \(11+11+5+5=32\). With exactly three choose \(9+9+9+5=32\). If all four have order 14 and some set has a term 3, 4 or 5, the other three sets each include 9, 10 and 11 and can bring the sum to 32. Otherwise all four sets are consecutive starting at 6 and we can choose four 8s.

## When there are at most seven squares

Let \(m=|V(H)|\) and suppose \(m\le7\). First consider no doubled edges, so \(H\) is a simple 4-regular graph and \(m\ge5\). For \(m=5\), \(H=K_5\), and every vertex belongs to six triangles. For \(m=6\), the complement is a perfect matching, and the four neighbors of each vertex contain four edges, giving four triangles through that vertex. In both cases all squares would have order 14 and any triangle gives a contradiction. For \(m=7\), the complement is a 7-cycle or a disjoint union of a 3-cycle and a 4-cycle. In the 7-cycle case, the neighbors of each vertex induce three edges, so again all squares have order 14. In the other case every vertex of the complement's 4-cycle belongs to three triangles in \(H\), so each has order 14. Two opposite vertices of this complement cycle and any vertex of its complement triangle form a triangle of \(H\) with two order-14 squares.

Now fix a doubled edge \(uv\). The two other neighbors of \(u\) and the two of \(v\) are disjoint because no triangle contains \(uv\). Hence \(m\ge6\). Between any two doubled pairs there can be at most one edge of \(H\). If there were two, they would meet distinct endpoints on each pair by the same no-triangle rule. Those two edges and the two doubled pairs would then form a 4-cycle with four order-6 squares.

For \(m=6\), every outside vertex is adjacent to exactly one endpoint of the fixed doubled edge. Thus a second doubled pair would have two edges between the pairs, already excluded. The other four vertices are undoubled and each has degree 4 in \(H\), with one neighbor among \(u,v\). They form a \(K_4\), so each belongs to three triangles within that clique. All four would have order 14, which is impossible on a triangle.

For \(m=7\), the endpoints of any doubled pair have precisely one common nonneighbor among the other five vertices of \(H\). Every other doubled pair must use that one nonneighbor, since at most one of its two endpoints can be adjacent to the fixed pair. Hence there are at most two doubled edges.

If there is just one doubled edge, write \(z\) for its common nonneighbor. The five undoubled vertices form a wheel. The vertex \(z\) must be joined to all four other undoubled vertices to reach degree 4. Each of those four has one neighbor in the doubled pair and must have two further neighbors among the four, so the four induce a 4-cycle. The wheel center belongs to four triangles, so its square has order 14. Every outer vertex lies on a 4-cycle through the center, so all four outer squares have order 6. Their 4-cycle contradicts the 4-cycle rule.

If there are two doubled edges, write them \(uv\) and \(wx\) and label their unique joining edge \(uw\). Each of the other three vertices \(a,b,c\) meets exactly one endpoint of each doubled pair. Every one of \(a,b,c\) therefore needs two more neighbors, so they form a triangle. Label the unique neighbor of \(u\) among them by \(a\). Then \(v\) meets \(b,c\). The 4-cycles \(u,v,b,a\) and \(u,v,c,a\) each require exactly one order-14 square among their two undoubled vertices, so \(b,c\) have the same order. The triangle \(v,b,c\) forces both \(b,c\) to have order 6 and then \(a\) to have order 14. The same argument for \(wx\) shows that \(w\) meets the unique undoubled vertex of order 14, namely \(a\).

The triangle \(v,b,c\) uses opposite corners of the order-6 square at \(v\). Its complementary pair of corners toward \(u\) is also opposite. By the two-square rule the pair toward \(v\) at \(u\) must be adjacent. Therefore the two remaining corners at \(u\) are adjacent as well. Those are the corners used at \(u\) by the triangle \(u,w,a\), a contradiction.

A spanning square family on at most 30 vertices has \(m\le7\), completing the proof.

## Two infinite families

For any \(m\ge3\), take \(m\) disjoint squares arranged on a cycle and put two joining edges between each consecutive pair. At each square, assign two corners to each neighbor in any way and use any bijections for the joining edges. Any three consecutive squares violate the two-edge rule.

There are also examples with a simple 4-regular quotient. For any \(m\ge7\), take the graph on a cyclically ordered set of \(m\) vertices in which two vertices are adjacent at cyclic distance 1 or 2. Replace each vertex by a square and assign its four incidences to the four corners in any way. In the quotient, each vertex lies in at least three triangles, since for a vertex labelled 0 the pairs \((-2,-1),(-1,1),(1,2)\) are all joined pairs of its neighbors. All squares would therefore have order 14, and any quotient triangle forces a forbidden cycle. These restrictions apply at any expanded order.
