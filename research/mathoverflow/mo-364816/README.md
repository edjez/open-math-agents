# Search a catalog for compatible lattices

`catalog_search.py` reads the SHSU archive one row at a time. The archive has one representative per unlabeled lattice, encoded as pairs `[lower, upper]` in the cover relation. The 14-node archive contains 16,873,364 lattices and expands to 2.03 GB. Verification here used the four- and five-node archives. [SHSU lattice catalog](https://profiles.shsu.edu/mem037/Lattices.html)

Supply a JSON array of allowed `[a, b, join, meet]` tuples on labels `0` through `n - 1`. An incomparable pair requires both orders of its tuple. For each catalog row, the search narrows possible labels using supported tuples and labels already assigned. It tries the remaining labels in the smallest domain first and emits one witness per compatible row. `labeling[i]` is the new label of catalog vertex `i`, and `covers` uses the new labels.

## Four-node example

```sh
cd research/mathoverflow/mo-364816
curl -fsS 'https://profiles.shsu.edu/mem037/Lattices/Lattice%20Cover%20Relations%204.txt.gz' -o /private/tmp/lefttosolve-lattice-4.txt.gz
printf '%s\n' '[[0,1,2,3],[1,0,2,3]]' > /private/tmp/lefttosolve-lattice-allowed.json
python3 catalog_search.py 4 /private/tmp/lefttosolve-lattice-4.txt.gz /private/tmp/lefttosolve-lattice-allowed.json
```

The example emits the chain and a diamond with incomparable labels `0` and `1`.

## Cross-check

```sh
curl -fsS 'https://profiles.shsu.edu/mem037/Lattices/Lattice%20Cover%20Relations%205.txt.gz' -o /private/tmp/lefttosolve-lattice-5.txt.gz
python3 -B check_catalog.py /private/tmp/lefttosolve-lattice-4.txt.gz /private/tmp/lefttosolve-lattice-5.txt.gz
```

Run the check from this directory in a Lean 4.33.1 shell with the project’s pinned mathlib on LEAN_PATH. It compares with an independent brute-force permutation search and the executable Lean specification for four-node inputs. It also compares with brute force on 37 five-node inputs.
