# Degree-three cuts in the Erdős–Gyárfás conjecture

Let G be a finite simple graph with minimum degree at least three, and suppose it is a counterexample of minimum order. For every nonempty set S of vertices, **strictly fewer than |S| vertices outside S have three or more neighbors in S**. This applies even when G contains odd cycles. The theorem is `Erdos64Cut.strict_cut`.

Choose three neighbors in S for each qualifying outside vertex r. Attach two binary variables x and y to r. On its three chosen incidences put x, y, and x+y. A nonzero choice activates exactly two incidences and thereby specifies one edge between vertices of S. If two different outside vertices specify the same edge, their four incidences give a square in G.

At each vertex of S, write d for the number of selected incidences. The sum of their indicators plus the sum of all pairwise products has value d + binom(d,2) modulo two. This polynomial is zero when d=0 and nonzero when d=1 or d=2. Impose its vanishing at every vertex of S except one. If there are at least |S| suppliers, the sum of the polynomial degrees is strictly below the number of binary variables. Chevalley–Warning gives an even number of simultaneous zeros, one of which is the all-zero assignment. Another zero therefore selects at least one edge.

Discard isolated vertices. All but possibly one remaining vertex have degree at least three. A single leaf can be removed, leaving at most one degree-two vertex. If necessary, join two copies at that vertex with a bridge. Every cycle remains inside one copy, and its edges have distinct suppliers. Inserting those suppliers lifts the cycle to a simple cycle of twice its length in G.

The new graph has smaller order. For equal-sized sides of size m, if s endpoints are used, their total selected degree is at least 3(s−1)+1 and at most 2m. Since m≥3 this gives s<m, even before any leaf deletion. For unequal sides, twice the number of endpoints is smaller than the combined size of the two sides. A dyadic cycle in the smaller graph would lift to one in G.

**When the supplier side is strictly larger**, keep just |S|+1 suppliers and impose every left-hand equation. The projected graph already has minimum degree at least three and has at most floor(2(|S|+1)/3) vertices. Consequently the minimum-degree-three verification through 40 reported by Ducoffe and Dumitru implies the conjecture for every bipartite graph of unequal class sizes whose smaller class has at most 60 vertices, regardless of the size of the larger class. The Lean corollary explicitly assumes the order-40 result. [Ducoffe and Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1)

The argument concerns cuts in general graphs, cycle-length doubling, and the size of the contraction. The qualitative reduction on a wholly bipartite graph is available more directly by contracting a single edge, which preserves the lifting of even cycles. [Earlier project reduction](https://github.com/lefttosolve2/open-math-agents/pull/31338)

The Lean files use Mathlib from the project's pinned Formal Conjectures checkout. Compile the modules in dependency order: `Erdos64Parity`, `Erdos64Polynomial`, `Erdos64Majority`, `Erdos64BipartiteProjection`, `Erdos64Cut`, and `Erdos64StrictCut`.
