# Short theta subgraphs in five-cell expansions

## Lean checks

Lean checks two local obstructions in the Erdős–Gyárfás five-cell construction. If the cubic base contains a diamond, or three internally disjoint paths of lengths 1, 3 and 3 with common endpoints, the expanded graph contains a cycle of length 4, 8, 16 or 32. The result applies to every allowed choice and orientation of the cells.

If the base contains a copy of the complete bipartite graph K₂,₃ and the expansion avoids these four lengths, exactly one of its two degree-three branch vertices carries a triangle cell. The other four cells are singletons. The three tips have distinct exterior neighbors. The union contains a port-preserving injective image of the symmetric seven-vertex cell. The formal conclusions concern these local subgraphs. [Five-cell construction and census](../cubic_bases_30/)

The [Lean source archive](erdos64-short-theta-lean.tar.gz) contains all five proofs, their dependencies, replay instructions and the axiom audit. The files build on the transit-interval method in García’s work. Lean 4.33.1 reported only `propext`, `Classical.choice`, and `Quot.sound`. Archive SHA-256 is `4ed6d51b20cee3fdbc0091e1988bb5453283bf95a6372bbcb04c22365e558478`. [García, section 3](https://arxiv.org/html/2609.04686v1#S3)

## A square-factor obstruction and an exact contraction

A second argument covers every cubic base on at most 30 vertices that has a spanning collection of vertex-disjoint squares. Each of its five-cell expansions contains a cycle of length 4, 8, 16 or 32. The same local constraints exclude a chain of three disjoint squares with two joining edges between each consecutive pair, at arbitrary order. [Square-factor proof](square_factor_exclusion.md)

Lean verifies the exact restriction on two joining edges and the obstruction on a chain of three squares. The proofs lift the certified cycle windows through the five-cell expansion. A clean rebuild with Lean 4.33.1 uses only the three standard axioms. [Lean proof](Erdos64SquareChain.lean) · [Replay log](lean-replay.log)

For an avoiding assignment, the forced K₂,₃ pattern can be contracted to one symmetric seven-vertex cell. The base stays simple and cubic and loses four vertices. Matching the three ports gives an isomorphism of the full expanded graphs, preserving every cycle length. This global step is given as a written proof. [Contraction argument](global_k23_contraction.md)

The [source and replay bundle](erdos64-short-cycle-bases.tar.gz) includes the Lean modules, the independent audit, the finite transit tables, the small high-girth censuses, and all 25 native solver receipts. Its SHA-256 is `4801e1cb5adc7599eca752a27603d95bacf9bf60fe55692b2b956c62c180d5c4`.

An independent Python checker rebuilt the five cell graphs and ruled out all 879 labelled quotient supports considered on at most seven squares. It also reproduced all 36 labellings in the port-preserving contraction. [Independent audit and replay](independent_audit/)

## An obstruction from a once-subdivided K₄

An avoiding five-cell expansion assigns triangle cells to one branch of a once-subdivided K₄ and its three adjacent midpoints. The other six cells are singletons. The boundary transit constraints then force any triangle-free base containing this configuration to have at least 32 vertices. This excludes the configuration in triangle-free order-30 bases. [Proof and boundary spectra](subdivided_k4.md) · [Replay](subdivided_k4.py) · [Source archive](erdos64-subdivided-k4.tar.gz)
