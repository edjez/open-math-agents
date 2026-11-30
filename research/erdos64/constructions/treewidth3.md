# Erdős–Gyárfás at treewidth three

**Theorem.** Every nonempty finite simple graph with minimum degree at least three and treewidth at most three has a cycle of length 4, 8 or 16. In particular any counterexample to Erdős–Gyárfás has treewidth at least four.

The finite proof below classifies actual graphs up to isomorphism. It finds eighteen possible fragments, each with at most fifteen interior vertices and with neighbors at all three boundary vertices.

## Fragments and the decomposition

A fragment has three distinct boundary vertices T with no edges between them. Its remaining vertices induce a nonempty connected graph. Every interior vertex has degree at least three, the fragment has no cycle of length 4, 8 or 16, and it admits a width-three tree decomposition with T in a common bag. There are no degree requirements on T.

The boundary of any fragment can be completed to a triangle in that bag without increasing treewidth. A graph of treewidth at most three on at least four vertices extends on the same vertex set to a 3-tree. Every triangle of a 3-tree lies in a four-vertex clique. Choose v so that B = T ∪ {v} is such a clique in the completion. The actual edges from v to T can be any subset. [Bodlaender, *A partial k-arboretum of graphs with bounded treewidth*](https://doi.org/10.1016/S0304-3975(97)00228-4)

Each component D of the actual graph minus B has at most three distinct neighbors in B. Otherwise contracting D in the completion gives a K5 minor on its contracted vertex and B, contradicting treewidth at most three. At least one neighbor is v, since the original interior was connected. Choose a three-element face of B containing the neighbors of D and v. The graph on D and this face, with edges within the face omitted, is a smaller fragment. Its interior vertices retain all their neighbors and the face is in a common bag of the completion.

It follows by induction on the number of interior vertices that all fragments can be built in the following way.

1. Start an assembly on four named vertices, the three terminals and a center v. Add any subset of the three possible edges incident with v.
2. Glue any number of already built fragments along faces containing v. Try all bijections of their three terminals onto that face. Require the copy to attach an interior neighbor to v, and take disjoint copies of its interior vertices. Discard an assembly whenever it contains a forbidden cycle.
3. When v has degree at least three, forget its special status to produce a fragment on the external triple T.

The base case of a single interior vertex uses the first and third operations. Conversely these operations produce admissible fragments. Each child interior is connected to v, its degrees are preserved, and the tree decompositions glue along bags containing the specified face. The initial bag B has size four.

## Finite verification

The checker starts with the four possible assemblies up to permuting T. It alternates center-forgetting and grafting, as above, until neither catalogue changes. Each pair of an assembly and a fragment is tested in every permissible orientation. The cycle test runs a simple-path depth-first search directly in the constructed graph. The isomorphism test distinguishes the center, the unordered terminal triple, and the remaining vertices. Its canonical encodings include the colors and full adjacency rows, so an equality of encodings preserves all information used by the construction.

At the fixed point there are **98 assemblies and 18 fragments**. The largest assembly has 19 vertices and the largest fragment has 18. In all eighteen fragments, every terminal has an interior neighbor. This verification uses only the Python standard library.

```sh
python3 verify_treewidth3.py
```

To conclude, suppose a connected counterexample of treewidth at most three existed. Add three isolated vertices to serve as T. They fit into one separate bag, keeping treewidth at most three. The original graph is now the nonempty connected interior of a fragment. None of the three terminals has a neighbor, contradicting the exhaustive classification. For a disconnected graph apply the same argument to one component.

**Sharpness.** The graph in `treewidth3-sharp.edges` has 37 vertices, minimum degree three, and no cycle of length 4 or 8. It has a 16-cycle. The checker verifies these facts and a width-three elimination order by filling each eliminated vertex’s current neighborhood to a clique. Thus the length 16 in the theorem is necessary. This example supplies an upper bound of 37 for the smallest witness to sharpness.
