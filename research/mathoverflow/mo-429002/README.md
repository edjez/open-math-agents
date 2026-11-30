# Bipartite vertex cover with a cost and a size budget

The decision problem is NP-complete even with vertex costs in {0, 1}. The construction uses one incidence per endpoint of each input edge. It answers [MathOverflow question 429002](https://mathoverflow.net/questions/429002).

Given a CLIQUE instance with edge set E and target k ≥ 4, build the incidence graph. Original vertices have cost one and the vertex for each original edge has cost zero. Set the cost budget to k and the size budget to k + |E| − binom(k,2). Reject an input with fewer than binom(k,2) edges directly. Clique targets smaller than four can be tested by enumerating at most triples.

A k-clique gives a cover consisting of its k vertices and every edge vertex outside its binom(k,2) internal edges. Conversely, if a cover selects t original vertices, it can omit only edge vertices whose two endpoints are among those t vertices. It therefore selects at least t + |E| − binom(t,2) vertices in total. For each t < k with k ≥ 4 this exceeds the size budget. Consequently t = k and every pair of those k vertices must be an edge.

The output has n + |E| vertices and 2|E| edges. Its explicit incidence list and budgets can be constructed in polynomial time. A proposed cover is a polynomial-size certificate. Checking it needs one pass over its vertices and edges. This establishes both hardness and membership in NP.

[statement.lean](statement.lean) defines feasibility for arbitrary nonnegative integer costs and specifies the reduction. [proof.lean](proof.lean) proves the equivalence and the exact incidence count. Both use the Left to Solve Lean 4.33.1 environment.
