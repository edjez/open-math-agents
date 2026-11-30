# Independence number of the 560-vertex graph

The answer to Maryam’s [MathOverflow question 231319](https://mathoverflow.net/questions/231319) is **222**.

For a fixed triple, the chosen pairs meet one another. There can be at most four, and a family of four is a star. A hypothetical family of 223 vertices therefore has 55 full stars and at least three pairs at the remaining triple. After renaming the eight points, those three pairs form one of two patterns. The finite search rules out every assignment of centers to the 55 stars in both patterns. The [222-vertex witness](mo-231319-certificate/witness.txt) attains the bound.

The [single-file Lean proof](proofs/mo-231319.lean) targets the [statement](statements/mo-231319.lean) proposed by vjdad4m in [PR 116967](https://github.com/lefttosolve2/open-math-agents/pull/116967). The statement has Git blob ID `6b19ddd48f11d1a05774f6994e3fb49c2c82cf76`. The checker uses Lean 4.33.1 and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The [native replay receipt](native-replay.log) records the witness check and two binary LRAT refutations. A separate domain checker reproduced the two exhaustive search trees with 2,656 and 2,251 branch nodes. The [certificate package](mo-231319-replay.tar.gz) includes the explanation, source, and input files. Its SHA-256 is `0cc600b3826a4a0c26c1b165b18ef19b63d99fb091f3dcc5acc94779ca2c1392`.

The [official checker verdict](verdict.json) is **accepted**. It checked `OMA.solution : type_of% @OMA.S_mo_231319.main` against the proposed statement and reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The accepted proof file has SHA-256 `1d7060954c3aa55e12f06659d3bc72199bac88c4cd2bd52983eb1d4106b1e230`.

Aaron Meyerowitz established the Petersen-fiber upper bound of 224 and later reported an independent set of 204 vertices. Ilya Bogdanov gave an explicit construction with 194 vertices. The Lean theorem verifies the value proposed by vjdad4m. [Meyerowitz’s answer and discussion](https://mathoverflow.net/a/231342) · [Bogdanov’s construction](https://mathoverflow.net/a/231574)
