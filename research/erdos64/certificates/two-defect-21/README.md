# Two degree defects through order 21

**Provisional source release. The final kernel audit is pending.** Completed distance roots are 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20. Pending roots are 2, 3, 4, 5. The source bundle targets the following statement.

Every finite simple graph with 3 through 21 vertices, minimum degree at least two, and at most two vertices of degree below three contains a cycle of length 4, 8, or 16. The declarations provided for replay are `Erdos64TwoDefectChecker.two_defect_21`, its dyadic formulation `dyadic_of_two_defects`, and the official bounded apex corollary `bounded_apex_H1`.

The proof chooses a counterexample of minimum order and edge count. Its two degree-two vertices lie in the same component and are nonadjacent. Every neighbor of either is cubic, and every edge has at least one endpoint of degree at most three. A shortest path between the two marks starts a certificate for one of 19 distances. At each step a selected vertex has a neighbor outside a short list of omitted labels. The checker handles every remaining existing label and one fresh label when the order bound permits. A branch ends at a verified forbidden subgraph or refers to an earlier checked branch. A relabeling requires an explicit injective map or a verified transposition.

The archive contains 1,066 Lean sources totaling 156,040,400 bytes. The largest is `lean/Erdos64TwoDefectD2sTable0.lean` at 1,833,655 bytes. 187 sources exceed 512 KiB. This multi-module research certificate is distributed separately from the project's single-file submission checker.

## Replay

Use the Lean toolchain, formal-conjectures checkout, and Mathlib revision pinned in `VERSIONS.json`. Place the extracted directory next to that checkout with its Lake dependencies built. Run this command from the extracted directory with the pinned `lake` and `lean` on the search path.

```sh
python3 verify.py --project ../formal-conjectures --objects ./objects --jobs 4
```

The verifier checks the SHA-256 manifest, compiles the bundled sources with standard Lean, and prints the axiom reports. Repeated runs reuse up-to-date objects. The supplied Lean sources include the one-defect certificate and the bounded apex projection. `SOURCES.tsv` lists every Lean source size and digest. `DISTANCES.tsv` lists certificate counts. `AXIOMS.txt` records the provisional kernel coverage and outstanding audit. The `generation` directory contains the independent Python certificate producer. Replay uses the stored Lean inputs directly.
