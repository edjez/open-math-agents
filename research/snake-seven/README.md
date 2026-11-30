# Induced paths in the seven-dimensional cube

An exhaustive C++ search recovers Kochut’s upper bound of 50 edges. An explicit 50-edge path also crosses one coordinate exactly once. The Lean proof verifies this example, including its sharp split into six-dimensional arms of lengths 25 and 24. See the [native search and replay instructions](native/README.md).

A path crossing a coordinate once splits into two induced paths on the opposite faces. Project the two faces to the same six-cube and reverse the first path. The projected paths start at the crossing vertex. If they shared a second vertex, the original path would have a chord across the two faces. The native search shows that the largest combined length of such a pair is 49. It checks relative coordinate permutations as well as the two individual paths. See the [pair enumerator](native/pairs.cpp) and its [output](native/pairs.log).

[OneAxis.lean](OneAxis.lean) formalizes the projection and its support-intersection property. [Reduction.lean](Reduction.lean) proves the upper bound from two explicit hypotheses, the six-cube pair bound and the case in which every coordinate is crossed at least twice. [SnakeWitness50.lean](SnakeWitness50.lean) checks the sharp example. The full computational upper bound has a native audit. The Lean files here prove the structural reduction and the lower bound.

The [independent SAT proof](sat/README.md) covers all 381 endpoint configurations up to symmetry. A separate checker replayed every resolution proof to a contradiction. The public companion contains the full manifest and a sample proof.

The Lean sources target the Left to Solve project’s pinned Lean 4.33.1 environment and its merged module `OMAReductions.R_SnakeInBox_snake_small_dimensions_R1`. From this directory, with the project and mathlib on the Lean search path, compile the witness and the reduction with the following commands.

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean -o OneAxis.olean OneAxis.lean
lean -o SevenSnake.olean SevenSnake.lean
lean -o SnakeForest.olean SnakeForest.lean
lean -o SnakeFaces.olean SnakeFaces.lean
lean SnakeWitness50.lean
lean Reduction.lean
```

The [four-cube linear-forest table and pruning lemmas](face-gate/README.md) are kernel-checked for every mask and provide reusable bounds for induced-path searches.
