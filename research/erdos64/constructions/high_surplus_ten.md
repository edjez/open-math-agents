# Excluding cubic surplus ten

Every counterexample to Erdős–Gyárfás minimized first by order and then by size has **ℓ ≥ 2h+11**, equivalently **3ℓ ≥ 2|V|+11**, where ℓ counts cubic vertices and h counts vertices of degree at least four. The earlier calculation excluded r=ℓ−2h≤9. This computation excludes r=10 using the same projection and Ducoffe–Dumitru's published exclusion through order 40. [Reduction and earlier counts](high_surplus.md) · [Ducoffe–Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)

| Nonisomorphic projections above order 40 | Degree profiles | Odd residual degree sums | Even residual degree sums | Search states | Complete graphs avoiding lengths 4, 8, 16 |
|---:|---:|---:|---:|---:|---:|
| 228,597 | 739,936 | 351,613 | 388,323 | 18,387,532 | 0 |

For r=10 the order is 3h+10. The surviving projections at h=11 through 20 numbered 7,977, 19,857, 36,642, 48,865, 49,029, 38,250, 21,137, 6,056, 760 and 24, respectively. The generator found no projection at h=21. The 70-vertex case at h=20 was therefore the last. The empty level certifies termination because every eligible projection has an eligible predecessor in a 2-degeneracy ordering. The generator removes only exact isomorphs. The census is an external computation. [Projection generator](high_surplus_seeds.py) · [Simple-path test](high_vertex_density.py)

For each labeled high-degree profile the verifier fixes all high incidences and completes only edges between cubic candidates. It tries every possible set of new neighbors of the next deficient vertex, up to transpositions of cubic vertices with identical open neighborhoods. These transpositions are automorphisms fixing the previous edges and the selected vertex. After each insertion it removes subsequent choices already reachable by a simple path of length 3, 7 or 15, which would close a forbidden cycle. An edge excluded by an existing path stays excluded in every extension. If a vertex needs every available neighbor, these incidences are mandatory. The verifier rejects a branch if mandatory incidences would overfill any vertex. No completion passed these three lengths, so a longer dyadic-cycle test was never needed. [Completion verifier](high_surplus_fast.cpp)

Each archived TSV row contains the original projection with its endpoint labels and the counters for that projection. The first 1,196 projections were also run with the slower reference verifier, which spent 4,148,876 states compared with 777,890 in the optimized verifier. Both gave the same profiles, parity counts and zero complete graphs on every one of those projections. The optimized builds using a 128-bit integer and a standard bitset also agreed on all 784 projections above order 64. [Per-projection results](high_surplus_10.tsv.gz) · [Reference verifier](high_surplus_completion.cpp)

## Reproduction

From this directory, with NetworkX 3.2.1 and a C++17 compiler, run

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic high_surplus_fast.cpp -o /tmp/high-surplus-fast
python3 high_surplus_seeds.py 10 /tmp/high-surplus-10.seeds
/tmp/high-surplus-fast 10 /tmp/high-surplus-10.seeds > /tmp/high-surplus-10.tsv
shasum -a 256 /tmp/high-surplus-10.tsv
```

The uncompressed TSV has SHA-256 `2a161eb49463d22787c71547c02e9d08ec6048c56cb6e5b608d94b6a3a8ca373`.
