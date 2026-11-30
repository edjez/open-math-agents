# An excess-sensitive edge bound for a smallest counterexample

A counterexample to Erdős–Gyárfás minimized first by its vertex count and then by its edge count satisfies
\[
\ell\ge 2h+X+10,\qquad |E(G)|\le 2|V(G)|-h-5 .
\]
Here \(\ell\) counts its degree-three vertices, \(h\) counts its vertices of degree at least four, and \(X\) is the sum of degree minus four over those \(h\) vertices. The two forms agree by the degree-sum formula. The excess-sensitive inequality with constant eight is verified in Lean. The improvement to ten uses the native computations below and Ducoffe and Dumitru's published exclusion through order 40. [Lean bound and hypotheses](high_degree_dispersion.md) · [Published order bound](https://arxiv.org/html/2609.28594v1#S5)

At order 43, the first order beyond the unrestricted native census, a critical counterexample would have **1≤h≤10**, **X≤33−3h**, and **h+X odd**. Indeed the unweighted bound gives 3h+11≤43, the inequality above gives the excess bound, and the degree sum is 129+h+X. A cubic graph of odd order is impossible. Such a counterexample must also remain connected after any two vertex deletions. [Unrestricted census through 42](min_degree_42/README.md) · [Separator bounds](separator_orders.md)

## Which cases need completion

Use \(L_i\) for the cubic vertices with \(i\) high neighbors, \(e=|L_2|\) and \(z=|L_0|\). The high vertices are independent and each cubic vertex has at most two high neighbors. Each member of \(L_2\) represents a distinct edge of the high-vertex projection \(Q\). Degree-sum parity and the earlier bound leave only \(2h-e+z=8\). The packing and rank bounds leave \(z=0\) or \(1\), orders 41 through 59, and 9,382 nonisomorphic possible projections. The known unweighted inequality \(\ell\ge2h+11\) also gives \(X>0\). [Projection, cycle-packing and fragment proofs](high_deficit_fragments.md) · [Unweighted bound](high_surplus_ten.md)

Jointly placing required triples, pentagons and short components eliminated every order from 48 upward. Running that test for all orders left 2,741 pairs of a projection and host order. The enumeration tested 25,863 pairs in total, with 57,081 alternative demands and 98,765,699 recursive calls. The full per-projection ledger includes a surviving demand wherever any was found. [Fragment census](high_deficit_41.tsv.gz)

| Host order | 41 | 42 | 43 | 44 | 45 | 46 | 47 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pairs surviving the fragment test | 893 | 935 | 374 | 299 | 132 | 54 | 54 |

## Reconstructing the host

Start with the subdivided edges of \(Q\) and the possible single vertex of \(L_0\). In the graph induced by all cubic vertices, each member of \(L_2\) has one free incidence, each member of \(L_0\) has three, and each member of \(L_1\) has degree two. Splitting the three incidences of the possible \(L_0\) gives paths between pairs of incidences and separate cycles consisting of \(L_1\) vertices. A path may have zero interior vertices. Undoing the split restores the original vertex. The cycle rank of the original cubic-induced graph is \(c+4-h\), where \(c\) is its number of components. Since \(X>0\), the component bound \(c\le h\) allows at most four separate cycles. [Component bound](mixed_stars.md)

The verifier tests all multisets of path and cycle lengths consistent with the host order and the previously established triple and pentagon budgets. A run of \(t\) successive \(L_1\) vertices supplies \(\lfloor t/3\rfloor\) disjoint triples. Criticality excludes pure triangles. A pure cycle must avoid power-of-two lengths, and when the pair-compatibility graph is bipartite its length is divisible by four, as shown in the fragment calculation. For each possible shape, the program pairs path incidences and gives every \(L_1\) vertex its single high neighbor. Reversing a path and permuting paths of identical length allow the lower incidence to be listed first and these lower incidences to be ordered. A cycle can start at a vertex with minimum high-neighbor label around that cycle.

A completed pure cycle, or a path with two \(L_2\) ends and no \(L_0\), is a component of the cubic-induced graph. If another cubic vertex will remain after its deletion, some high vertex must have at most two surviving neighbors. Otherwise the remaining cubic vertices and all the high vertices of positive surviving degree give a smaller graph of minimum degree three after isolated vertices are discarded. The witnessing high vertex has at least two neighbors in the deleted component. The program uses this necessary test only when there is a distinct \(L_2\) outside that component. During placement, a high incidence already outside a component remains outside. Each remaining \(L_1\) vertex supplies only one further high incidence, which also bounds how many high-degree deficits can be filled.

Every new two-edge segment is checked against old simple paths of lengths 2, 6 and 14 between its endpoints. A closing edge is checked against old paths of lengths 3, 7 and 15. These tests detect cycles of lengths 4, 8 and 16. At a completed host the program checks every high degree and searches for a simple cycle of length 32. The initial subdivided projection cannot itself contain a cycle of lengths 4, 8 or 16, by simplicity and the cycle exclusions in \(Q\). A surviving graph would be emitted as an edge list and stop the search. [Host completion verifier](high_deficit_completion.cpp) · [Census driver](high_deficit_finish.py)

## Reproduction

From this directory, using a C++17 compiler and NetworkX 3.2.1, run

```sh
clang++ -std=c++17 -O3 high_deficit_fragments.cpp -o /tmp/high-deficit-fragments
python3 high_deficit_bound.py /tmp/high-deficit-fragments /tmp/high-deficit-41.tsv --minimum 41
clang++ -std=c++17 -O3 high_deficit_completion.cpp -o /tmp/high-deficit-completion
python3 high_deficit_finish.py /tmp/high-deficit-completion /tmp/high-deficit-41.tsv /tmp/high-deficit-finished.tsv --jobs 4
shasum -a 256 /tmp/high-deficit-41.tsv /tmp/high-deficit-finished.tsv
```

The fragment stage exits with status one when it finds partial placements to pass to the final stage. Its uncompressed TSV has SHA-256 `235a980440917d03dc44e268b75a7f0b38b8deca84b6e49f1d782331fdda2834`.

Every one of the 2,741 surviving projection and host-order pairs was ruled out. Together their shape trees contained 1,238,373 nodes. The host search made 45,891,921 calls at shape boundaries and 5,613,446,230 calls inside components. Six representative inputs were independently replayed with a fresh build, and all recorded counts matched. The simple-path rejection routine also agreed with an independent depth-first enumeration in 600 tests. The uncompressed final TSV has SHA-256 `245911da792d07e4a1d54afe4923e5138ac39365cfebc60ddb8a7d8422d00167`. [Complete results for every input](high_deficit_finished.tsv.gz)
