# A finite obstruction and two near-covers for MO 314229

Bernardo Recamán asks whether all $1\times2,2\times3,\ldots,N\times(N+1)$ oblongs can be partitioned into tilings of two or more squares, using each oblong once. [Original question and examples](https://mathoverflow.net/questions/314229)

No prefix ending at N ≤ 33 can tile two or more squares. The computational part is a native exhaustive search on integer-grid placements. It gives a lower bound on a possible witness.

For indices at most 28, enumerate all subsets of at most ten labels. A square has even side since every tile has even area. When the area is an even square, search integer placements from a skyline, filling the leftmost cell at a locally lowest level interval. In a completion, the tile covering this cell must start there. The width of the interval must be a sum of widths of distinct remaining tiles whose heights fit. Testing that necessary condition and then branching over both orientations preserves completeness. The catalogue tested 24,821,332 subsets and 246,486 candidate boards. Exactly 175 sets tiled a square, with 2 sets of size 7, 19 of size 8, 53 of size 9 and 101 of size 10. All 175 witnesses are included.

Every tiled square therefore needs at least seven labels. Every square of side below 16 would use at most seven labels, since the first eight oblongs already occupy 240 cells. None occurs in the catalogue. For two squares with sides at least 16, the possible pairs through N=28 are 24+28 at N=15, and 24+68 or 40+60 at N=24, where a plus separates side lengths. The exact geometric searches reject all three pairs. For three squares, two use at most ten labels because the smallest uses at least seven. Among disjoint catalogue pairs lying in a common prefix, only one leaves square area. Its complement at N=28 has side 52 and nine labels and is absent from the exhaustive catalogue. Four squares require N=28 and four seven-label sets, whereas only two seven-label sets exist. The total area at N=29 is 8,990, congruent to 2 modulo 4, so squares of even side cannot cover it.

Two explicit squares of sides 30 and 64 use 22 of the first 26 labels, omitting 3, 18, 23 and 25. Another two squares of sides 52 and 76 use 26 of the first 30 labels, omitting 5, 12, 23 and 26. The verifiers check individual cells against the supplied coordinates.

## The extension through N = 33

For N=30,31,32 there are no two-square area decompositions with positive even sides. At least seven pieces are required in any square with these indices. To see this and to find the possible small anchors, the supplemental catalogue checks all masks involving labels 29 through 32 that either have at most eight pieces, or have at most ten pieces and one of the side lengths appearing in the following three-square decompositions.

| N | Possible triples of sides at least 16 |
|---|---|
| 30 | (24,40,88), (40,56,72) |
| 31 | (16,60,84), (20,36,96) |
| 32 | (24,24,104), (40,72,72) |

For its boundary filter, any tile spanning the entire side bypasses the filter. Otherwise the top, bottom, left and right boundary supports each include two different corner tiles. Opposite supports are disjoint. Each adjacent pair intersects in precisely its unique corner tile. On each edge, the edge length minus the sum of its labels counts tiles presenting their longer side to the edge. At each corner, precisely one of its two edges sees the longer side. The filter tests all possible supports and all 16 choices of corner orientations, then the skyline search decides every surviving mask.

In a three-square partition at least one square uses at most ten labels. In a four-square partition the two smallest by cardinality both use at most eight, since the smallest uses at least seven and N ≤ 32. These exhaust all possible numbers of squares. The new enumeration added 20 sets and the anchor search left 73 distinct residual pairs. Enumerating all area-feasible subsets for the smaller cardinality group in both possible orientations of the two side lengths produced 58,271 partitions. The geometric checks rejected all of them. N=33 is excluded by the same area congruence as N=29 (any N congruent to 1 modulo 4 is excluded).

## Unbounded order classification

Compress all distinct x- and y-coordinates in a tiling to their integer ranks, leaving W and H positive coordinate slabs. Each right or top coordinate is realized by an edge of some rectangle, so W,H ≤ the number of tiles. Up to transpose the finite ranked layouts can be enumerated by placing the next rectangle at the leftmost lowest empty position in a skyline. Every noninitial slab boundary must occur as the right or top edge of a rectangle, which gives the pruning test in the enumerator.

For each layout, assign a positive integer length to every slab. Each tile gives a linear equation equating the difference between its horizontal and vertical span to +1 or −1. Equality of the outer spans supplies another linear equation. Rational row reduction examines both sign choices for every tile. The number of free coordinates is at most one for every enumerated system, as both elimination routines verify. In the one-free-coordinate case, the parameter is an actual slab length, hence an integer. Clearing denominators, intersecting all positivity inequalities and checking the residue classes modulo the common denominator exhausts its domain. Coincident label expressions are rejected, and the verifier tests individual labels for repetition.

There are no squares made of at most six distinct oblongs at any scale. Exactly two label sets work with seven tiles, producing squares of sides 16 and 22. Exactly 22 label sets work with eight tiles, with sides from 18 through 72 and largest label 39. All three small-order conclusions allow arbitrarily large tile labels and square sides. The seven- and eight-piece classifications were computed independently using Python rational arithmetic and exact integer row elimination in C++ on the ranked layouts. The complete lists and the original run counts are included.

The unrestricted enumeration now includes exactly 118 nine-oblong label sets and 736 ten-oblong label sets. The supplemental archive includes coordinates and exact replay. Three separate affine constructions tile squares for every integer parameter at least two, using 19, 20 or 21 distinct oblongs whose minimum label grows without bound. [Enumeration](supplement.md) · [Constructions](affine-note.md)

[The affine library](affine-library-note.md) gives 7,307 distinct families with symbolically verified placements for every integer parameter at least two. The accompanying exact-cover search through label 1,200 found no prefix assembled from the tested 105,214 inventories. This is a restriction on the library.
