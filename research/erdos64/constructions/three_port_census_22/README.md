# Four connected three-port gadgets through order 22

Up to isomorphism and permutation of the ports, exactly **four** connected simple graphs on at most 22 vertices have three distinct vertices of degree two, all other vertices of degree three, and no cycle of length 4, 8 or 16. Their orders are 3, 7, 7 and 15. The degree sum is 3h−3 on h vertices, so only odd gadget orders occur. In this range 4, 8 and 16 are all possible power-of-two cycle lengths.

For each pair of ports, the table gives all attainable transit lengths. Transit here counts the edges in a simple internal path **plus one**. Subtract one from both endpoints for internal edge lengths. The intervals include both endpoints.

| Gadget order | Transit sets for the three port pairs, up to permutation | Rooted occurrences in the census |
|---:|---|---:|
| 3 | [2,3], [2,3], [2,3] | 4 |
| 7 | [3,7], [3,7], [4,7] | 2 |
| 7 | [3,7], [3,7], [3,7] | 2 |
| 15 | [4,15], [4,15], [6,15] | 1 |

In the rooted encoding, add a fresh vertex adjacent to the three ports. This gives a connected simple cubic graph, with the fresh vertex distinguished. Deleting the distinguished vertex reverses the construction. Thus every gadget occurs among the single-vertex deletions of the connected cubic parents. Gadget isomorphisms extend to isomorphisms of rooted parents, and rooted isomorphisms restrict to gadget isomorphisms. The four distinct transit signatures separate the four rows. A direct automorphism check relates all rooted occurrences within each row. [All witnesses and their masks](census.log) · [Independent witness check](verify_roots.py)

## Coverage

The inputs comprise all 7,875,918 nonisomorphic connected cubic parents from order 4 through 22. The counts are from the House of Graphs connected cubic lists. In the supplied labelings there are 172,054,384 possible choices of distinguished vertex. The verifier accounts for all of them. [Source catalogue](https://houseofgraphs.org/Cubic) · [Input URLs, counts and uncompressed SHA-256 digests](inputs.json)

| Parent order | Parents | Connected deletions avoiding 4, 8 and 16 |
|---:|---:|---:|
| 4 | 1 | 4 |
| 6 | 2 | 0 |
| 8 | 5 | 4 |
| 10 | 19 | 0 |
| 12 | 85 | 0 |
| 14 | 509 | 0 |
| 16 | 4,060 | 1 |
| 18 | 41,301 | 0 |
| 20 | 510,489 | 0 |
| 22 | 7,319,447 | 0 |

For each parent, choose a remaining candidate vertex and search its deletion for a forbidden cycle. A witnessed cycle survives deletion of every vertex outside that cycle, so all those candidates can be discarded at once. When a candidate survives, an explicit connectivity test precedes the enumeration of simple paths between its three ports. The cycle search tries each length 4, 8 and 16, roots each prospective cycle at its smallest label, and extends a path through distinct larger vertices until its last vertex can close the cycle. [C++ verifier](verify.cpp)

The four rows coincide with the nontrivial rows found earlier in the recursive three-edge-sum construction. The present census tests every connected gadget in the stated degree and order range. The recursive theorem has its own bound of 14 on the orders of its cubic factors. [Recursive three-edge sums](../three_edge_sums.md)

## Replay

From this directory, run the following with Python 3 and a C++17 compiler.

```sh
python3 replay.py --download
```

The replay downloads any missing inputs, checks each decompressed input's SHA-256, recompiles the verifier, and compares all roots and counts to the recorded output. A final independent Python traversal enumerates all simple paths on each recorded deletion, checks that it has no forbidden cycle, and verifies the rooted automorphisms. With the input files already present in the supplied archive, run `python3 replay.py` for an offline check.

In `census.log`, a `root` row gives the parent order, the one-based graph row in its input file, the graph6 record, the zero-based deleted vertex, and three masks. For increasing port labels a,b,c the masks correspond to ab, ac, bc. Bit t records the existence of a transit of length t. A `total` row gives the parent order, input count, connected surviving deletions, and disconnected surviving deletions. The latter count is zero at every order. This is a native finite enumeration.
