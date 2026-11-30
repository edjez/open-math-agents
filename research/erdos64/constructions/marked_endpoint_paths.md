# Odd and even paths from a degree-two mark

Let $G$ be a finite simple graph with no cycle of length 4, 8, or 16. Suppose $s$ has degree two, $r\ne s$ has degree at least two, and every other vertex has degree at least three. **Every $x\ne s$ has two simple paths from $s$, one of length in $\{1,3,7,15\}$ and one of length in $\{2,4,8,16\}$.** This follows at every order covered by the one-defect census. Lean proves it through order 21; the independently replayable native census gives it through order 37. [Lean theorem](../lean/Erdos64MarkedEndpoints21.lean) · [Native census](marked_paths.md)

For the odd path, use $sx$ if it is an edge. Otherwise add it. Only $r$ can remain below degree three, so the one-defect theorem supplies a cycle of length 4, 8, or 16. That cycle must use the new edge. Removing it gives the required simple path.

For the even path, use a common neighbor if there is one. Otherwise identify $s$ with $x$. Every other neighbor of $s$ regains its lost edge at $x$. If $s$ and $x$ were adjacent, this suppresses $s$ and joins its two neighbors by a fresh edge. The quotient preserves the original degree of every surviving vertex as a lower bound, so its only possible defect is $r$. A cycle of length 4, 8, or 16 in the quotient must pass through the merged vertex. It lifts to a path between the two originals, since otherwise it would already be a cycle of the same length in $G$. This part only needs the one-defect theorem at order $|V(G)|-1$, giving a Lean bound of 22 and a native bound of 38 for the even path alone. [Identification theorem](../lean/Erdos64MarkedEndpoints.lean)

If both neighbors of $s$ have degree at most three, at most seven vertices lie within distance two of $s$. For at least $|V(G)|-7$ endpoints, the two paths therefore have lengths in $\{3,7,15\}$ and $\{4,8,16\}$.

In particular, every edge incident to $s$ belongs to an odd cycle of length 3, 5, 9, or 17. Close its even path with the edge itself. Since $s$ has degree two, this cycle contains both of its incident edges. The even-path bounds of 22 and 38 apply.
