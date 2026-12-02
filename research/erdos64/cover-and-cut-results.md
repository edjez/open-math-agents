# Graph covers and small cuts in Erdős 64

A dyadic cycle has length a power of two, starting at four. These Lean results give ways to carry a known cycle to a larger graph or to rule out a proposed smallest counterexample.

## Lifting a cycle

In an ordinary voltage graph the edge labels lie in a group. Following a simple circuit of length $m$ multiplies its starting sheet by the circuit's total voltage $g$. When $g$ has finite order, the lifted cycle has length $m\,\operatorname{ord}(g)$. The Lean proof tracks the base vertex and sheet to prove that all vertices before the first return are distinct. A dyadic base cycle therefore lifts through any regular cover with a 2-group of voltages. This formalizes the classical voltage-graph construction. [Lean source](lean/Erdos64VoltageLift.lean) · [Gross and Tucker](https://doi.org/10.1016/0012-365X(77)90131-5)

The four-sheet case allows arbitrary edge permutations. Following a base circuit induces a permutation of four sheets. It has an orbit of size one, two, or four, since any three-cycle fixes the remaining sheet. Consequently every cover with four sheets over a base cycle of length $2^a$ contains a cycle of length $2^a$, $2^{a+1}$, or $2^{a+2}$. The sheet counts that force such an orbit for every possible permutation are exactly 1, 2, and 4. Every odd sheet count of at least three permits one odd cycle, and every even count of at least six permits disjoint cycles of lengths 3 and the remaining odd number. This sharpness statement concerns lifts of the chosen cycle. The theorem takes an explicit labelling of the fibers and a perfect matching over each base edge. [Four-sheet theorem](lean/Erdos64VoltageLift.lean)

## Bipartite shores

A shore is one side of an edge cut. In the cubic, nonbipartite case of the merged R5 reduction, a bipartite induced shore on at least four vertices has at least six outgoing edges. With six outgoing edges and at least five vertices, the two color classes have the same size and each supplies three of the edges. [Cubic proof](lean/Erdos64BipartiteShore.lean) · [Merged R5 reduction](https://github.com/lefttosolve2/open-math-agents/pull/132953)

For the full conjecture, suppose all smaller graphs of minimum degree at least three have a dyadic cycle. A graph of minimum degree at least three also has one if it has a bipartite induced shore with both colors nonempty and at most three outgoing edges. The proof applies R5's weighted cut inequality to each color separately. [Root induction step](lean/Erdos64WeightedBipartiteShore.lean)

## A short-cycle obstruction in the mixed-degree case

When the high-degree vertices form a projected five-cycle, at most one consecutive pair of its cubic suppliers can be adjacent in a graph avoiding eight-cycles under the R5 degree hypotheses. Two neighboring shortcuts would require four neighbors at a cubic vertex. Two separated shortcuts give an explicit eight-cycle. [Lean proof](lean/Erdos64HighCycleShortcuts.lean) · [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594)

The matching argument also gives an explicit 4-, 8-, or 16-cycle for every three-shift Haar graph of a finite group with an abelian subgroup of index two. [Proof and earlier odd-order work](haar/cyclic_normalizer.md)

The Lean sources use Lean 4.33.1. The weighted-shore file imports the merged R5 module. The high-cycle file imports the archived high-vertex contraction. Each result reports only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The general conjecture remains open.
