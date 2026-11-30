# Placing cubic components and triples on the same high-vertex projection

Every counterexample minimized first by order and then by size, of order at least **48**, satisfies **ℓ≥2h+X+10**. The fragment test leaves orders 41 through 47 for D+z=8. The subsequent exact host completion excluded every remaining case. [Full result](high_deficit_completion.md)

Let h count high vertices, ℓ count cubic vertices and X=Σ(deg(v)−4) over high vertices. Let Lᵢ denote the cubic vertices with i high neighbors. Put e=|L₂|, z=|L₀| and D=2h−e. The profile gives ℓ=2h+X+D+z. The excess-sensitive inequality ℓ≥2h+X+8 and degree-sum parity leave only **D+z=8** to exclude for a bound of ten. The mixed-star argument reduces it to D=7, z=1 at orders through 51, or D=8, z=0 at orders through 59. Also ℓ≥2h+11, so every such host has order at least 3h+11 and X>0. [Deficit and order bounds](high_degree_dispersion.md) · [Mixed stars and cubic-component rank](mixed_stars.md) · [Unweighted surplus bound](high_surplus_ten.md)

## Packing and boundary capacities

Each L₂ vertex supplies an edge of the high-vertex graph Q. This graph is dyadic-cycle-free and 2-degenerate. For budget eight, enumerating these graphs by adjoining a vertex with up to two earlier neighbors reaches an empty level at order 16. Exact isomorphism tests produce 9,382 projections in total. An ordinary triple is a path of three L₁ vertices. A family of vertex-disjoint triples gives extra projected vertices of degree two with distinct edge suppliers. The two outer high labels of one triple are distinct. Two triples cannot have the same unordered outer pair, since their length-four paths between the labels would form an 8-cycle. Enumerating all sets of unordered pairs for which adding the corresponding vertices keeps the projected graph free of 4-, 8- and 16-cycles gives an upper bound p on any disjoint family. The search may stop upon reaching M(D)−h, since the augmented projection has the same deficit. [Projection packing proof](../lean/Erdos64PackedProjection.lean) · [Cutoff enumerator](high_vertex_density.py)

For each L₁ type use its singleton high label, and for each L₂ type use the endpoints of its edge. Two types at distance two in the cubic-induced graph have disjoint high sets, by 4-cycle exclusion. The path they form with the intervening low vertex gives a length-four path between any choice of the two high labels. In Q with the endpoint suppliers' own edges removed, a simple path between the labels of length 2, 6 or 14 would close a dyadic cycle in the host. Call a pair compatible when it passes these tests. Let R connect compatible singleton labels and a count the L₂ types compatible with any type. An L₁ vertex touching L₂ but not L₀ has another low neighbor of type L₁ or L₂, so its L₂ neighbor must be among those a types. Each L₂ vertex has only one low neighbor.

An isolated cycle of L₁ vertices cannot have length three. Deleting it and any high vertex losing every neighbor would otherwise leave minimum degree three, since no label can occur twice on a triangle. Along any pure L₁ cycle, labels at distance two form an edge of R. If R is bipartite, the cycle length must be divisible by four. In that case a pure cycle of admissible length j has j≤10⌊j/3⌋/3. Otherwise j≤11⌊j/3⌋/3 except when j=5. These inequalities follow directly for j≤20 and from j≤3⌊j/3⌋+2 thereafter.

A pure pentagon has a deletion witness of degree four in the host with two consecutive occurrences and Q-degree at most two. In cyclic order, write its labels a,a,b,c,d. The labels a,b,d form a triangle of R, and a,c is also an edge of R. For consecutive unequal labels, the other arc gives a high-to-high path of length six, so paths of lengths 1,5,13 in Q between the labels are forbidden. The verifier enumerates these necessary constraints. A high vertex a can witness at most ⌊(4−deg_Q(a))/2⌋ such pentagons. The three triangle edges used by one actual pentagon cannot occur in the triangle of another, by the length-eight obstruction for disjoint windows. These two counts and p give an upper bound f on the number of pentagons.

In a path of j successive L₁ vertices, at most max(0,j−2)≤3⌊j/3⌋ have both low neighbors still on the path. The other L₁ vertices meet L₀ or L₂. Counting these boundary vertices and the pure cycles gives the initial upper bound

\[
 |L_1|\le 3z+a+
 \begin{cases}
 \lfloor10p/3\rfloor& R\text{ bipartite},\\
 \lfloor(11p+4f)/3\rfloor&\text{otherwise}.
 \end{cases}
\]

## From lengths to simultaneously required subgraphs

Detach each zero-high vertex into three terminal incidences in the cubic-induced graph. The resulting strands have (e+3z)/2 terminal pairs, and all remaining components are pure L₁ cycles. A strand may have no internal L₁ vertex. At most 3z strands use a terminal incidence of L₀. The cubic-induced graph has cycle rank at most four because X>0, so it has at most four pure cycles.

For each strand and pure cycle with j L₁ vertices, choose ⌊j/3⌋ disjoint consecutive triples. Let q≤p count all triples and t count those on strands. A dynamic program bounds the total vertices on pure cycles, trying each possible admissible cycle length, charging ⌊j/3⌋ from q−t, using exactly F≤f pentagons and at most four cycles in all. Write C for the resulting upper bound and m=(e+3z)/2.

At most t strands contain three or more internal vertices. There are therefore at least k=max(0,m−t−3z) whole low components whose two endpoints are L₂ and which have zero, one or two internal L₁ vertices. For length j≤2 define the loss to be 2−j. The sum of these losses over the k selected components is at most
\[
  B=3t+2m+C-|L_1|.
\]
Indeed all strand residues j−3⌊j/3⌋ lie between zero and two, and the sum of their deficits from two is 3t+2m minus the total internal strand length. The selected components contribute only part of this nonnegative sum. A negative B is impossible.

Every candidate must consequently admit disjoint placements of **k short components with total loss at most B, F pure pentagons, and q−F additional ordinary triples**. The short components use no chosen triple, and exactly one chosen triple is inside each selected pentagon. When one demand implies another, testing the weaker demand suffices to cover both. Discarding a pentagon from a placement can supply a separate triple.

## Checking placements in the host

Start with the once-subdivided Q, including every L₂ vertex. The verifier enumerates disjoint terminal pairings for the short components, every assignment of their internal high labels, pentagon label patterns up to rotation and reversal, and ordinary triples with both outer labels and **the center's own high label**. Every new low vertex has its indicated high edge. The fragments can share high vertices. A missing edge between different triples can be omitted when taking a subgraph of the host.

The host has more than 25 cubic vertices in this range, so deleting one short component or pentagon leaves cubic vertices elsewhere. A short component must have a deletion witness among its incident high vertices. No high has three neighbors on a component of at most four positions, since within either parity class repeated labels at distance two would form a 4-cycle. A witness therefore has exactly two neighbors in that component and degree four in the host. The same conclusion holds for the pentagons. The verifier retains all possible witnesses for each placed component and requires that at least one still has degree at most four after every placement. The partial high-degree excess Σ max(0,degree−4) can never exceed the final X=|V(G)|−3h−8. It rejects any additional edge closing a 4-, 8- or 16-cycle by testing for a simple existing path of length 3, 7 or 15. These are all necessary conditions, so failure to place every alternative demand excludes the host. Success gives a partial subgraph only.

The two files implement the profile, length accounting and simultaneous placement in one pipeline. The enumeration is external to Lean. The per-projection TSV includes the original endpoint labels, four profile bounds and one entry per host order that needed a placement test. Each entry records the order, number of alternative demands, search calls and first successful demand if any. [Native verifier](high_deficit_fragments.cpp) · [Counting and reproduction driver](high_deficit_bound.py)

## Verified range

Of the 9,382 nonisomorphic projections, 3,871 required at least one placement search. Across 9,393 projection and host-order pairs, the verifier considered 14,779 alternative demands and visited 15,147,895 recursive states. No demand was feasible. Host orders 56–59 already failed the preceding inequalities. An independently coded prototype, using separate tests when attaching each fresh vertex, likewise excluded every order from 48 upward. [Per-projection results](high_deficit_48.tsv.gz)

| Host order | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Projections needing a placement test | 2,890 | 1,615 | 2,222 | 1,234 | 754 | 501 | 132 | 45 |

## Reproduction

From this directory, with NetworkX 3.2.1 and a C++17 compiler, run

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic high_deficit_fragments.cpp -o /tmp/high-deficit-fragments
python3 high_deficit_bound.py /tmp/high-deficit-fragments /tmp/high-deficit-48.tsv --minimum 48
shasum -a 256 /tmp/high-deficit-48.tsv
```

The uncompressed TSV has SHA-256 `972b5f42dd2465772af39c5e228a09ac518d5b60f5d8a5b105ae343588f8383f`.

To include orders 41 through 47, use `--minimum 41`. The driver exits zero when all partial placements are excluded and one when at least one placement survives. For example, the nine-high-vertex projection with global ID 360 admits six disjoint ordinary triples at order 47, even with the high-degree budget enforced.
