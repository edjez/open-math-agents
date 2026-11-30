# Bipartite graphs with up to two degree-two vertices

Every nonempty finite simple bipartite graph on at most **113 vertices**, with minimum degree at least two and at most two vertices of degree two, contains a cycle of length **4, 8, 16 or 32**. The two exceptional vertices can lie on either side. The finite input is the exhaustive order-37 one-defect census. [Census and reproduction](marked_paths.md)

## A reduction that scales with the census

Suppose every graph on at most L vertices with one distinguished vertex of degree at least two and all others of degree at least three has a 4-, 8- or 16-cycle. Then the bipartite statement holds through order

\[
2\left\lfloor\frac{3L+1}{2}\right\rfloor+1.
\]

Write m for the size of the smaller color class and use its vertices as receivers. Choose exactly m suppliers on the other side, with at most one degree-two supplier. If that side is larger and contains both exceptional vertices, omit one of them. If both sides have the same size, choose the side with at most one exception. All neighbors of a chosen supplier are still available. This choice saves the extra supplier used in the earlier same-color argument. [Earlier order-64 reduction](marked64.md)

Use the weighted polynomial pair-selection lemma on the chosen suppliers. At least one supplier selects a pair and every active supplier selects exactly two neighbors. All nonisolated receivers except possibly one have selected degree at least three. Two suppliers selecting the same pair form a 4-cycle in the original graph. Otherwise contract each supplier to its selected edge and remove any exceptional leaf. The resulting nonempty simple graph has at most m edges, one vertex of degree at least two and all other vertices of degree at least three. Each cycle lifts to a simple cycle of twice its length, because different projected edges have different suppliers. [Pair selection](../lean/Erdos64MixedMarks.lean) · [Contraction and leaf removal](../lean/Erdos64BipartiteBudget.lean)

With h projected vertices and e edges, the degree sum gives 3h ≤ 2e+1 ≤ 2m+1. The displayed order bound therefore gives h ≤ L. The projection, counting, cycle lifting and deduction from the finite hypothesis are verified in Lean. The order-37 enumeration is a separate C++ check. [Parameterized Lean theorem](../lean/Erdos64MarkedBounds.lean)

Ducoffe and Dumitru verified every bipartite minimum-degree-three graph through order 66. The marked bound also permits two degree-two vertices. [Ducoffe and Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5)

## Kernel-checked finite case

The order-21 one-defect statement already has a complete Lean certificate. Its general longest-path verifier checks forced neighborhoods and transfers an earlier proof across a vertex permutation fixing the distinguished label. At order 21 this replaces 9,524 search nodes with 2,688 fresh nodes and 1,498 references to earlier cases. The parameterized theorem above therefore gives the two-mark result through order 65 entirely in Lean. The same finite certificate proves the bounded-bank step in the project's original reduction. [Order-21 certificate](../lean/Erdos64SmallFiniteCertificate.lean) · [Relabeling lemma](../lean/Erdos64Rebase.lean) · [Checked bounded-bank submission](https://github.com/lefttosolve2/open-math-agents/pull/137048) The unconditional theorem and its bounded apex consequences can be imported together. [Certified finite corollaries](../lean/Erdos64MarkedFinite.lean) · [Marked bipartite submission](https://github.com/lefttosolve2/open-math-agents/pull/137667)
