# A once-subdivided K₄ in a five-cell base

Let `G` be a simple cubic base whose expansion by the five cells avoids cycles of lengths 4, 8, 16, and 32. Suppose `G` contains a subdivision of `K₄` with exactly one midpoint on each of its six edges. Then some branch vertex `d` and its three adjacent midpoints have triangle cells. The six other vertices have singleton cells. The ten cells have total order 18. If `G` is triangle-free, the subdivision is induced and `G` has at least 32 vertices. In particular this configuration is excluded in every triangle-free 30-vertex base with an avoiding expansion.

## Excluding 15-cells

For a simple base cycle, let the unused slot at a vertex be its third incident edge. The possible expanded cycle lengths are the interval between the sum of the transit minima and the sum of the cell orders. Each transit length counts both ports. The intervals can be added independently because a simple base cycle visits each cell once. The minima are 1 for a singleton, 2 for a triangle, 3 or 4 for a 7-cell, and 4 or 6 for a 15-cell. A 15-cell has one marked port. Its transit minimum is 6 when the unused slot is the marked port and 4 otherwise.

A hexagon containing a 15-cell has upper endpoint at least 20, and two 15-cells raise it to at least 34. If the upper endpoint is below 32, the five smaller cells have total order at most 16. Their odd orders sum to at most 15. For a cell of order `s ≤ 7`, its transit minimum is at most `(s+1)/2`, giving a combined lower endpoint at most `6 + (15+5)/2 = 16`. The interval then contains 16. If the upper endpoint reaches 32 and the hexagon contains at most four 15-cells, the lower endpoint is at most `4·6 + 2·4 = 32`, so the interval contains 32. Consequently an avoiding hexagon containing a 15-cell must have five or six 15-cells and its lower endpoint must exceed 32. With five 15-cells the sixth cell has order 7 and all five marked ports must be unused. With six 15-cells at most one marked port can be used.

The four subdivided triangular faces of `K₄` are hexagons. Two such faces share the subdivision of one edge, which contains three vertices. If one face has a 15-cell then it has at most one vertex of any other order, so every face contains a 15-cell. If a branch vertex has order 7, pick another branch vertex. The two faces containing both vertices force the second branch to have order 15 and to omit its marked port. At that branch these faces omit different slots. Hence all four branch vertices would have to be 15-cells. Each branch is on three faces, which omit three distinct slots there. Each branch uses its marked port on two faces. This gives eight marked-port uses, while four faces permit at most four. This excludes 15-cells throughout the subdivision.

## The remaining configurations

The companion `subdivided_k4.py` derives the six transit profiles for orders at most 7 from the explicit cell graphs in `independent_audit/check.py`. At each face it fills every previously unassigned vertex with every possible profile, retaining an assignment exactly when its interval avoids all four forbidden lengths. After the four hexagons it checks the three octagons from the Hamiltonian cycles of `K₄`. The successive counts are `617, 4133, 2326, 447, 80, 6, 4`. The script checks the final assignments against the four claimed placements. The six singleton and four triangle cells have order 18.

## Boundary transit lengths

Assume the base is triangle-free. Two midpoints on incident `K₄` edges cannot be adjacent, since their common branch gives a triangle. For opposite `K₄` edges, write `p = m(d,a)` and `q = m(b,c)`, where `m(u,v)` denotes the midpoint of `uv`. The base path `p,d,m(d,b),b,q` consists of three triangle cells and two singleton cells. An edge `pq` would close a cycle with expanded window `[8,11]`. Therefore every midpoint has an exterior edge and the subdivision is induced.

Label the triangle branch `0` and the other branches `1,2,3`. The four rows below represent all distinct pairs of boundary ports under permutation of `1,2,3`. A simple internal expanded path from one boundary port to another visits each cell at most once. Two visits would require four distinct incident edges at one base vertex, counting the boundary edges at the ends. It therefore projects to a simple path in the subdivision. A base path visiting `n` vertices with `t` triangles contributes precisely the integer interval `[n+t,n+2t]`. Enumerating those paths gives the internal spectra below. Every simple exterior base path between the same midpoints, with all intermediate vertices outside the subdivision, has an exterior transit interval from its intermediate cells. Each integer in that interval must lie in the corresponding last column, since any combination of an internal and an exterior transit gives a simple expanded cycle.

| Edges with the two midpoints | Internal transit lengths | Permitted exterior transit lengths |
| --- | --- | --- |
| `01` and `02` | `[6,17]` | `[11,14]` or `≥27` |
| `12` and `13` | `3, 5, [10,15]` | `[7,10], 12, [14,16], [23,26], 28` or `≥30` |
| `01` and `12` | `[4,5], [8,17]` | `[9,10], [13,14], [25,26]` or `≥29` |
| `01` and `23` | `[6,17]` | `[11,14]` or `≥27` |

The script checks every multiset of one to four exterior transits from the six possible `(minimum, order)` pairs. To survive, its summed interval must be contained in the corresponding exterior spectrum. All four rows reject every multiset of one, two or three transits. Only the second row permits any multiset of four transits. It permits two, so an exterior path through four vertices can only join two singleton midpoints.

## Counting vertices outside the subdivision

For each midpoint `i`, call its exterior neighbor `aᵢ`. The six `aᵢ` are distinct, as a repeated vertex would give an exterior path through one vertex. Each `aᵢ` has two other neighbors, denoted `bᵢ` and `cᵢ`. They lie outside the subdivision, since every exterior edge from the subdivision has one of the six `aᵢ` as its outside endpoint. These twelve neighbors are distinct from the `aⱼ` and from one another, using the exclusions through two and three exterior vertices respectively. This accounts for 18 outside vertices.

Consider the six vertices `bᵢ,cᵢ` associated with the three triangle midpoints. Each has two further incident edges. An edge to the other vertex of its pair would make a triangle with `aᵢ`. An edge to `bⱼ` or `cⱼ` of a different pair would give an exterior path through four vertices joining a triangle midpoint to another midpoint. The vertices `aⱼ` already have all their neighbors accounted for. Thus the twelve further edges go to additional outside vertices, each of degree at most three, so there are at least four such vertices. The subdivision and the outside vertices give at least `10 + 18 + 4 = 32` base vertices.
