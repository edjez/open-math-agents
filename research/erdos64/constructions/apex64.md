# A finite reduction for graphs that become bipartite after one vertex deletion

Let G be a finite simple graph of minimum degree at least three, on at most 64 vertices. Suppose that deleting a vertex z leaves a bipartite graph. If G has no 4-cycle, there is a simple graph H on 3 to 21 vertices with minimum degree at least two in which at most two vertices have degree two. Every simple cycle in H gives a simple cycle in G of twice its length.

Take the smaller color class B of G−z, of size m ≤ 31, and choose any m vertices from the other class as suppliers. Their neighbors in G all lie in the receiver set B ∪ {z}. This set has at least three elements, because each supplier has degree at least three. The suppliers have at least three choices each, but there are m+1 receivers.

Fix b in B. At most one supplier sees both z and b, since two would yield a 4-cycle. If such a supplier exists, remove its option to choose z. Identify the labels z and b temporarily. No supplier sees both labels now, so this identification preserves each supplier's number of choices. There are m suppliers and m receiver labels. At most one supplier has fewer than three choices, and it still has at least two.

Apply the [weighted pair-selection lemma](../lean/Erdos64MixedMarks.lean) with the merged label exempt. A nonempty selection uses either zero or two choices at each supplier. Every active nonexempt receiver has at least three selected incidences. Split the label again. A selected pair forms an edge of a graph Q on the active receivers. No pair is repeated, since repeated pairs give a 4-cycle. Its edges are labeled by distinct suppliers, disjoint from the receivers, so every cycle in Q lifts to a simple cycle of twice its length in G. There are at most 31 edges, and all vertices outside {z,b} have degree at least three. The edge zb is absent. Therefore any selected pair includes an ordinary receiver and Q has at least four vertices.

While a vertex of degree at most one remains, delete it. It must be marked. Replace its mark by its neighbor, if it has one, keeping the other mark. This preserves the minimum degree of three outside at most two marks. Each deletion starts on at least four vertices because on at least three vertices some receiver is unmarked and hence has at least three neighbors. Thus the procedure terminates with at least three vertices. Its result H has minimum degree at least two. The degree sum gives 3|V(H)|−2 ≤ 2|E(H)| ≤ 62, proving the order bound.

Consequently, a dyadic-cycle theorem for the stated 21-vertex family implies a cycle of length 4, 8, 16 or 32 in G. The order bound, lifting of all cycle lengths, and the implication for the bounded bank branch of the official reduction are formalized. The official wrappers take the finite theorem as a hypothesis. [Pair selection](../lean/Erdos64ApexPairs.lean) · [Pruning](../lean/Erdos64TwoCore.lean) · [Projection](../lean/Erdos64ApexProjection.lean)

## The finite census

A C++ enumeration of all necessary partial degree completions through order 21 found no graph avoiding 4-, 8-, and 16-cycles. The fixed-mark traversal visited 221,631,985 states. The dynamic traversal visited 59,040,456 states. This completes the computer-assisted proof of the stated apex result. The census is external to Lean's kernel. [Enumerator](two_marked_min_degree.cpp)

To verify exhaustiveness, designate two distinct vertices containing all actual degree-two vertices, taking arbitrary additional marks if needed. Choose a spanning subgraph of a putative counterexample that is edge-minimal for the individual degree targets. No edge joins two vertices strictly above their targets, since deleting such an edge would preserve every lower bound. Start from the two marked vertices. At a processed vertex below its target, the enumerator tries each subset of eligible existing neighbors followed by enough fresh vertices to reach the target. New neighbors receive consecutive labels. This can reproduce a subset of the edges of the chosen witness, including edges to previously processed vertices. Along that branch neither forbidden cycles nor adjacent vertices above their targets can arise. Processing all discovered vertices would exhibit a counterexample, even if there were still undiscovered vertices in the original graph.

The dynamic traversal starts within a connected component, rooting at a degree-two vertex when one exists. It makes a separate branch when an ordinary vertex of current degree at most two is about to be processed, and permits that vertex to have target two. Along the branch corresponding to a chosen counterexample one may wait until encountering the second true degree-two vertex. The ordinary branch always remains available.

Run from the directory containing the source. Exit status zero means the search exhausted all branches without a witness.

```sh
clang++ -std=c++17 -O3 two_marked_min_degree.cpp -o two-marked-min-degree
./two-marked-min-degree 21 fixed
./two-marked-min-degree 21 dynamic
```

## The bounded bipartite bank

There is also a direct one-defect reduction for the bounded bank. In a bipartite graph on at most 65 vertices whose two marked vertices have opposite colors, let m ≤ 32 be the size of a smaller color class and retain exactly m suppliers from the other class. They include at most one marked supplier. Thus the weighted pair-selection inequality 2m+1 < 2m+2 still holds, and the one-defect projection through order 21 applies.

In the official bounded bank C each terminal edge has a unique neighbor in C, and these two neighbors have opposite colors because trimming the 19-edge terminal path gives a path of length 17 in C. Each of them loses at most one ambient neighbor when restricting to C, and every other bank vertex retains its full degree. The bank has at most 65 vertices. Therefore the one-defect census already supplies a dyadic cycle in C and hence in the ambient graph. [65-vertex projection](../lean/Erdos64BankProjection.lean)
