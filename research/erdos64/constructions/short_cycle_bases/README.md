# Short theta subgraphs in five-cell expansions

Lean checks two local obstructions in the Erdős–Gyárfás five-cell construction. If the cubic base contains a diamond, or three internally disjoint paths of lengths 1, 3 and 3 with common endpoints, the expanded graph contains a cycle of length 4, 8, 16 or 32. The result applies to every allowed choice and orientation of the cells.

If the base contains a copy of the complete bipartite graph K₂,₃ and the expansion avoids these four lengths, exactly one of its two degree-three branch vertices carries a triangle cell. The other four cells are singletons. The three tips have distinct exterior neighbors. The union contains a port-preserving injective image of the symmetric seven-vertex cell. The formal conclusions concern these local subgraphs. [Five-cell construction and census](../cubic_bases_30/)

The [Lean source archive](erdos64-short-theta-lean.tar.gz) contains all five proofs, their dependencies, replay instructions and the axiom audit. The files build on the transit-interval method in García’s work. Lean 4.33.1 reported only `propext`, `Classical.choice`, and `Quot.sound`. Archive SHA-256 is `4ed6d51b20cee3fdbc0091e1988bb5453283bf95a6372bbcb04c22365e558478`. [García, section 3](https://arxiv.org/html/2609.04686v1#S3)
