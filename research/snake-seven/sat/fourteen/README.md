# Fourteen Lean-checked endpoint cases in the seven-cube

An induced path with 51 edges would have one of 381 canonical pairs of endpoint configurations. Lean 4.33.1 excludes cases 79, 210, 218, 253, 284, 298, 301, 337, 341, 368, 371, 372, 373 and 376. The theorem `SnakeQ7.upper_of_other367_public` reduces the upper bound of 50 to the other 367 cases. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`.

The [checkpoint archive](checkpoints.tar.gz) collects the composition source and compiler log, the fourteen compiled case results, their individual build receipts, the endpoint coverage source, and the regeneration driver. The individual receipts identify the exact formulas and refutations used. Their hashes and the hashes of all fourteen sets of compiled case files were checked against the composition manifest. Rebuilding the numerical proofs from source requires the larger per-case inputs described in the [full native census](../README.md).

Archive SHA-256 is `06249519e371e1128d3696a62398df2583d27c1092c0b37f2f444e0ae664846a`.
