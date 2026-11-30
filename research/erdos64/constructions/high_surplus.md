# A cubic surplus of at least ten

The next census excludes equality at ten and strengthens the bound to ℓ ≥ 2h+11. [Surplus-ten results and verifier](high_surplus_ten.md)

In a counterexample to Erdős–Gyárfás minimized first by order and then by edge count, let ℓ count the cubic vertices and h count the vertices of degree at least four. Then **ℓ ≥ 2h+10**, equivalently **3ℓ ≥ 2|V|+10**. Ducoffe and Dumitru established ℓ ≥ 2h+3 and excluded every graph through order 40. The argument here uses their finite bound and an additional exhaustive search. The structural reduction and the bound ℓ ≥ 2h+8 for orders at least 38 also have independent Lean proofs. [Checked density bound](../lean/Erdos64CubicSurplus.lean) · [Finite edge certificate](../lean/Erdos64SparseSix.lean) [Ducoffe–Dumitru, sections 3 and 5](https://arxiv.org/html/2609.28594v1)

Write r=ℓ−2h, so the order is 3h+r. High vertices are pairwise nonadjacent by edge minimality. Each cubic vertex has at least one cubic neighbor. Classify the cubic vertices by their number of high neighbors, which is zero, one or two. Each vertex with two high neighbors supplies an edge of a graph Q on the high vertices. Repeated edges would produce a 4-cycle in G. Each cycle of Q lifts to a cycle of twice its length, so Q avoids all dyadic cycles. A subgraph of Q with minimum degree three would be smaller than G and would contain a dyadic cycle by minimality. Thus Q is 2-degenerate. [Carr’s cubic-neighbor theorem](https://arxiv.org/abs/2605.22844) · [Lean projection and degree bounds](../lean/Erdos64HighDensity.lean)

Let e=|E(Q)|, D=2h−e, and let dᵥ denote the original degree of high vertex v. The numbers of cubic vertices with two, one, and zero high neighbors are respectively e, Σdᵥ−2e, and L₀. Hence

\[
r=D+\sum_v(d_v-4)+L_0,\qquad d_v\ge\max(4,\deg_Q(v)).
\]

Every nonempty 2-degenerate Q can be built from one vertex by adjoining vertices with at most two earlier neighbors. Adjoining a vertex with k earlier neighbors increases D by 2−k and never decreases Σ(max(0,deg_Q(v)−4)). Consequently the partial graph must satisfy D+Σ(max(0,deg_Q(v)−4))≤r at every step. The generator tries all zero-, one-, and two-neighbor choices and removes exact isomorphs. A new two-neighbor vertex closes a dyadic cycle precisely when the two old neighbors have a simple path of length two less than a dyadic length. The final empty level proves there are no larger projections. If h=0 then |V|=r, so the known order-40 bound covers this case for r≤9. [Seed generator](high_surplus_seeds.py) · [Path and isomorphism checks](high_vertex_density.py)

For each Q with 3h+r>40, enumerate the labeled high degrees satisfying the displayed identity, with any leftover budget assigned to L₀. Subdivide each edge once, attach dᵥ−deg_Q(v) fresh cubic candidates to each high vertex, and introduce L₀ further candidates having no high neighbor. These steps prescribe all incidences involving high vertices up to a relabeling of cubic vertices. The remaining low-low degree sum is 3ℓ−Σdᵥ, which must be even.

For each parity-compatible profile, the verifier selects an underfull cubic candidate and tries every possible set of neighbors needed to give it degree three. Every newly created cycle visits that candidate and two of its neighbors. In the graph with the candidate omitted, a simple path of length 2, 6 or 14 between those neighbors gives exactly a newly closed 4-, 8- or 16-cycle, provided at least one of the two incident edges is new. The verifier checks all such pairs, including pairs of new neighbors. No search reached a complete graph avoiding these three lengths. [Completion verifier](high_surplus_completion.cpp)

| r | Surviving Q above order 40 | High-degree profiles | Odd degree sums | Search states | Complete graphs |
|---:|---:|---:|---:|---:|---:|
| 7 | 17 | 17 | 17 | 0 | 0 |
| 8 | 2,195 | 3,216 | 1,156 | 85,273 | 0 |
| 9 | 24,515 | 56,660 | 29,634 | 1,208,982 | 0 |

At r=7 all 17 surviving projections have D=7. No projection above order 40 can therefore realize r≤6, because its order at r=7 would be at least as large and its budget would still pass. The two larger runs reach h=15 and h=18 respectively, with empty next levels. A second run at r=8 generated every graph with D≤8 before filtering its high-degree excess and recovered the same counts at every order. The density-profile theorem is kernel-checked in Lean. The numerical exclusions above are external computations.

## Reproduction

With Python 3.9, NetworkX 3.2.1 and a C++17 compiler, run from this directory. Each compressed TSV stores the actual projection as its last column. The verifier returns zero after exhausting the input, one for a completed witness, and two on input errors.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic high_surplus_completion.cpp -o /tmp/high-surplus-complete
python3 high_surplus_seeds.py 7 /tmp/high-surplus-7.seeds
/tmp/high-surplus-complete 7 /tmp/high-surplus-7.seeds > /tmp/high-surplus-7.tsv
python3 high_surplus_seeds.py 8 /tmp/high-surplus-8.seeds
/tmp/high-surplus-complete 8 /tmp/high-surplus-8.seeds > /tmp/high-surplus-8.tsv
python3 high_surplus_seeds.py 9 /tmp/high-surplus-9.seeds
/tmp/high-surplus-complete 9 /tmp/high-surplus-9.seeds > /tmp/high-surplus-9.tsv
shasum -a 256 /tmp/high-surplus-7.tsv /tmp/high-surplus-8.tsv /tmp/high-surplus-9.tsv
```

| Per-seed data | SHA-256 of uncompressed TSV |
|---|---|
| [Surplus 7](high_surplus_7.tsv.gz) | `5a15b31f11d97e723ed5a915d4e4b249a4a1016b9658b1b15a418747e773b4ed` |
| [Surplus 8](high_surplus_8.tsv.gz) | `3ccc824035397beb19a28537f913109856bc47713435c3a03842a2fa3ed90ca8` |
| [Surplus 9](high_surplus_9.tsv.gz) | `99c89d0768276816eede44b98a9983542e8eca51c236920e675cc890f3d46dac` |
