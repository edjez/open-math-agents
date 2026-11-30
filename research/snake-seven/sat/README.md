# Seven-cube induced paths: independent SAT certificates

A length-51 induced path in the seven-cube would give a satisfying assignment in one of 381 fixed-endpoint formulas. CaDiCaL 2.1.2 returned UNSAT for every formula. A separate streaming checker replayed all 126,439,919 positive-hint LRAT additions and verified an empty clause in each case. The 381 binary proofs occupy 10,429,282,745 bytes. The aggregate manifest records their SHA-256 hashes and the hashes of the 381 compressed archives (5,824,526,874 bytes total).

## Reproduce the compact audit

Run from this directory with Python 3 and a C++17 compiler.

```sh
c++ -std=c++17 -O3 lrat_rup.cpp -o lrat_rup
python3 coverage.py
python3 audit_manifest.py --archive q7-51-pair371.tar.gz --checker ./lrat_rup
```

The first Python command independently expands every orbit and checks all 7,600 admissible labeled endings. It regenerates a table of explicit coordinate permutations and reversal choices. The second regenerates every DIMACS file from the endpoint data, matches every CNF hash against the manifest, checks the recorded totals, and independently replays the supplied seven-cube certificate. Every shard can be independently solved with the release tagged `rel-2.1.2` in `arminbiere/cadical`. For example, when `cadical` is on PATH:

```sh
python3 worker.py 371 replay --seconds 3600
./lrat_rup replay/q7-51-pair371/problem.cnf replay/q7-51-pair371/proof.lrat
```

The sample archive is 1,883,896 bytes. Its proof derives an empty clause in 56,775 steps from 17,513 clauses. The full run retained each generated CNF, raw proof, solver log, replay receipt and archive on Cedar under `/output/lefttosolve-proofs/snake-sat/certificates/`. Each durable archive was read back and SHA-256 checked. The manifest SHA-256 is `e3f4c03b9749e84ae7f41453987c24515bf80c04b29ecfb65cb43c6bd23511c7`.

## Why the formulas cover a hypothetical path

A longer induced path has a 51-edge prefix. Translate its first vertex to zero by XOR. Its first three flips use different coordinates. Equal consecutive flips would revisit a vertex, and equal first and third flips would make the fourth vertex adjacent to the first. Normalize those axes to 0, 1 and 2, giving the ordered vertices 0, 1, 3, 7. Read the last three edges backward. Their flips are likewise distinct. The final endpoint has odd parity, and none of its four ordered end vertices can equal or neighbor a vertex of the start piece. Enumerating these conditions gives 7,600 labeled endings. The permutation group of the unused axes and reversal of the full path reduce these to 381 representatives. The independent orbit audit assigns each ending to exactly one representative and verifies an affine cube isometry for it.

Strip the first and last three vertices, preserving the two inner endpoints. The remaining 46 vertices must avoid the deleted vertices and their neighbors, except for the appropriate retained endpoint. Restrict to the connected component of the first retained endpoint. Select exactly 23 vertices of each relative parity, using standard Boolean cardinality totalizers. Orient every edge between selected vertices. The root has no predecessor, the tail has no successor, and every other selected vertex has one of each wherever required. The generator also excludes three selected neighbors at any selected vertex and all four vertices of a square.

For a path assignment, orient edges forward. Give the vertex at position i the binary half-rank floor(i/2). The rank stays fixed from an even position to an odd one and increments modulo 32 on the next step. Thus all rank and incidence clauses hold. Conversely, rank and vertex parity together advance by one modulo 64 on any selected directed edge. A directed cycle would need at least 64 vertices, exceeding the selected total of 46. Unique predecessors and successors consequently form a single induced path between the prescribed endpoints.

## Controls and Lean scope

The unspecialized model found induced paths of 13 edges in Q5 and 26 edges in Q6, and refuted 14 and 27 edges respectively. Both positive assignments were checked clause by clause and their paths reconstructed. Both negative proofs were independently replayed. The paired formulation likewise closed all 23 negative Q5 cases and all 36 negative Q6 cases and supplied verified examples at both positive lengths. Omitting the modular rank admits a spurious disconnected solution for the Q6 negative control.

The Lean 4.33.1 sources in `lean/` establish the induced-walk trace, fixed-end trimming and neighborhood exclusions, orientation, predecessor and successor uniqueness, the half-rank recurrence, color totals, clipped-totalizer arithmetic, coordinate symmetry, reversal, and the first-three-flip and endpoint-distance lemmas. An actual 914-clause Q5 formula has a kernel-checked UNSAT proof with the standard axioms. The Q7 DIMACS refutations were independently replayed by the C++ checker. A full Lean theorem connecting the published seven-cube target, exact emitted clauses and all Q7 certificate replays is still open.

The [endpoint geometry](official-endpoint-geometry.tar.gz) joins the walk normalization to [128 checked endpoint rows](kernel-coverage-381.tar.gz) covering all 381 representatives. [Q5UpperCNF.lean](lean/Q5UpperCNF.lean) is a full Lean refutation for an independent five-cube control formula. The corresponding seven-cube clause encoding and its entire refutation still require a joined Lean proof.

The [complete 381-case reduction](formal-381-reduction.tar.gz) contains Lean sources for the endpoint coverage, the geometric normalization and the implication from all 381 representative cases to the official seven-cube upper bound. The [five-cube control](kernel-q5-control.tar.gz) includes a complete Lean reflection check for a smaller CNF and its LRAT certificate. The 381 seven-cube refutations have been replayed with the independent native verifier.

The [exact CNF compiler and its Lean proof](exact-cnf-381.tar.gz) show that a 51-edge induced path would satisfy one of the 381 numbered formulas. The Linux Lean compiler exported 119,440,941 bytes of DIMACS, covering 6,951,805 clauses. All 381 files matched the independently certified inputs byte for byte. The remaining all-Lean step is reflection of the seven-cube LRAT refutations.

A [complete kernel replay for seven-cube case 371](kernel-shard371-checked.tar.gz) checks the empty clause directly from the literal input formula. The final proof uses 4,221 original clauses, 25,251 derived clauses and 428,970 unit-resolution operations. The formula-level axiom audit uses only `propext` and `Quot.sound`. The archive SHA-256 is `76a0c2fc66b687e49e76ef7f8d39f97b298df7250a1ed6c4f54471556d6c247d`.

## A representative case for the original cube graph

In case 371, Lean proves CaseLift.no_canonical_trace for the original graph semantics. All 4,221 retained premises refer to the ordered geometric clauses checked in the DIMACS input. This joins the earlier resolution proof to the graph theorem for that case. The graph archive has SHA-256 e33f5b6221f32d4cb3885d1cd107aeda60b193615b4a39b011a0ba05f78f4f43. The replay driver includes the manifest of all 381 cases, per-case checkpointing, exact clause matching, and an aggregate checker that requires every individual case. Its SHA-256 is b69adbe85a94b6638b790afc2c3bd38f2b1bd556ff9f5da76423824fad90f54a.

Median case 79 passed the numerical and graph-level Lean checks on Cedar in 31 minutes 41 seconds. The 290 modules prove the contradiction for its exact input and rule out the corresponding official graph trace. An independent restart from the finished checkpoint succeeded. [Case receipt](receipt-079.json)

Lean has checked four canonical cases directly against the graph statement, with original identifiers 79, 253, 371 and 373. The aggregate theorem requires the other 377 cases. The [four-case source, receipts and axiom audit](four-case-publication.tar.gz) has SHA-256 e431f73ebe035ce00f10c9e5aa4cf9f8f9b3d277e00467416ceebd5f04d95a99.
