# The three-port census at order 23

A cell is a finite connected simple graph with exactly three vertices of degree two and every other vertex cubic. Joining a fresh cubic vertex to the three degree-two ports gives a connected cubic parent. Deleting that distinguished vertex recovers the cell. It therefore suffices to take every connected cubic parent on 24 vertices and test every possible deletion.

The primary checker intersects the vertex sets of the squares, then of the eight-cycles. A possible deletion must belong to every such cycle. In the final stage, an exact simple-cycle search seeks a 16-cycle avoiding the proposed deletion. Each discovered witness also rejects every other candidate deletion outside that cycle. Remaining deletions are checked for connectivity and their complete port-transit masks are printed. All cycle searches use distinct vertices, can start at the smallest vertex of the cycle, and test the closing edge.

The implementation also checks the necessary port conditions before the 16-cycle search. Each nonadjacent pair of ports must have at least one path of length 3, 7 or 15 and at least one path of length 4, 8 or 16. A failure is only counted as a rejection after a 16-cycle avoiding the same deletion has been found in the original graph. Consequently the conclusion of this run is independent of the earlier one- and two-defect bounds.

The two disjoint modulo-2 shards contain 59,132,314 and 58,808,221 parents, matching the 117,940,535 connected cubic parents in the [House of Graphs catalogue](https://houseofgraphs.org/Cubic). Only 2,141 parents had any possible deletion after the square and eight-cycle tests. The 2,473 candidate trials through the 16-cycle stage produced zero connected or disconnected three-port survivors. The reported root totals count native trials in the census labelings.

An independent unpartitioned pass verified all 117,940,535 parents and 259,542,578 proposed root deletions. It found zero connected or disconnected survivors. The direct rooted checker tests 4, 8 and 16 in sequence inside each proposed vertex deletion. It enumerates simple paths on the adjacency lists and retains a single orientation of each closed cycle. It does not use the square-intersection routine, the global eight-cycle census or the port restrictions.

## Restrictions for later orders

In a square-free cubic three-port cell the triangles are vertex-disjoint. Sharing one vertex in a cubic graph would require sharing an edge, and two triangles sharing an edge form a square around the shared edge. A triangle in a bridgeless cell of order greater than three has at most one port, since two ports would leave a bridge from its third vertex to the rest of the graph.

Contract all triangles simultaneously in the completed cubic parent, excluding any triangle that uses the fresh root. A triangle cannot have two external edges to the same vertex, since this gives a square in the cell or two ports in one triangle at the root. Two contracted triangles cannot be joined by parallel edges, since two joining edges and the two internal triangle edges would already form a square. The quotient is therefore still connected, simple and cubic.

If the cell has \(h\le31\) vertices and \(t\) triangles, the quotient has \(h+1-2t\) vertices. If this were at most 14, the parent would be obtained by cubic three-edge sums of that quotient and copies of \(K_4\), one for each triangle expansion. The established small-factor closure would then force a dyadic cycle through length 128 after deleting the root. At this order only lengths 4, 8 and 16 fit. Thus a new cell at orders 23, 25, 27, 29 or 31 has at most 4, 5, 6, 7 or 8 triangles respectively.

A connected shore on at most 23 vertices separated from a cubic graph by a three-edge cut can survive without 4-, 8- or 16-cycles only at orders 1, 3, 7 or 15. For a larger-than-singleton shore whose three boundary edges do not meet distinct vertices, strip the first degree-one vertex. The sum of deficits \(3-\deg\) drops from three to at most two. Its 2-core is nonempty, since a connected shore of this degree sum and order greater than one has more edges than a tree. Further leaf deletions do not increase the deficit sum. The two-defect bound excludes this case. With three distinct ports the completed order-23 census and its smaller predecessors apply.


## Replay

The archive includes the vendor source and the two filters. The replay builds both filters, reruns the two disjoint primary shards, reruns the reference check, and checks the totals against the recorded result. It uses a C compiler and Python 3.

```sh
sh replay.sh
```


## Selected larger parent orders

The larger searches are restricted by the girth of the completed parent. There were no retained cells from the 21 order-28, 546 order-30 or 30,368 order-32 cubic parents of girth at least seven. The input graph6 counts come from the earlier complete Snarkhunter generation for these orders, and the deletion check uses the independent census through order 22 with its label representation widened to 32 vertices.

The completed order-26 girth-at-least-five stratum excludes 25-vertex cells whose completed parents lie in this class. It covered 31,478,584 parents. A total of 256 parents passed the first two cycle tests for some root, and 288 root trials were closed by the 16-cycle stage. Girth-three and girth-four parents at order 26 remain outside this stratum. The optional replay command `sh replay.sh --order26-girth5` reruns it.
