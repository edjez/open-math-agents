# A local commutation condition for short dyadic cycles

Suppose a graph contains three matchings between two disjoint, injectively labelled vertex sets. Label the first matching by the identity and the other two by injections `U` and `V`. Assume the three images of every label are distinct. If `U(V(y)) = V(U(y))` at `y = x, V(x), V(V(x))` and `U(x)` for some label `x`, the graph contains a cycle of length 4, 8, or 16. [Lean theorem](Erdos64Rectangle.lean)

The proof examines ten labels on four unit squares in the `U,V` lattice. It tries a cycle in their corresponding bipartite graph. If two labels on the same side coincide, it propagates their equality along the matching maps using injectivity, then either finds a different cycle or contradicts the distinctness of the three images. Lean checks every cycle and equality inference. The additive Haar graph with distinct shifts `0,u,v` in an abelian group is a corollary, since its translations commute everywhere.

Check with Lean 4.33.1 and its compatible Mathlib environment. From this directory, add the generated `Erdos64Haar.olean` to the Lean module search path before running `lean Erdos64Rectangle.lean`. The standard-library script `python3 -B rect_lean.py` emits the finite certificate. The axiom checks for both exported theorems appear in [lean-check.txt](lean-check.txt).
