# Four-cube bounds for induced-path search

An induced path intersects each four-dimensional face in a linear forest. For every one of the 65,536 subsets of a four-cube, the certificate gives the largest size of an induced linear forest contained in that subset. The maximum for the whole cube is eight. Splitting a seven-cube into eight parallel faces therefore gives a computable upper bound on any continuation of an induced path.

The Lean proof checks the table recurrence for every subset. The combined pruning rule applies three face partitions and restricts the available vertices to the reachable component. A separate lemma permits reuse of a checked dead state at the same depth, endpoint and count of introduced coordinates when a larger mask forbids more vertices.

Run `sh replay.sh` in Lean 4.33.1 with mathlib and the merged `OMAReductions.R_SnakeInBox_snake_small_dimensions_R1` module on the Lean path. The final lemmas are `SnakeStrongGate.strongGate_sound` and `SevenSnakeReuse.h2_of_cached_batches`. They establish which subtrees can be discarded. A complete seven-cube upper-bound proof additionally needs every remaining search subtree to close.
