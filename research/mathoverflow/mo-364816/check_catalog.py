"""Cross-check the small SHSU archives with brute permutations and Lean."""

import json
import os
import random
import subprocess
import sys
import tempfile
from itertools import permutations, product
from pathlib import Path

from catalog_search import LabelingSearch, read_catalog


def independent_requirements(n, covers):
    reach = set(covers) | {(i, i) for i in range(n)}
    while True:
        extended = reach | {(a, d) for a, b in reach for c, d in reach if b == c}
        if extended == reach:
            break
        reach = extended
    required = set()
    for a, b in product(range(n), repeat=2):
        if (a, b) in reach or (b, a) in reach:
            continue
        uppers = {v for v in range(n) if (a, v) in reach and (b, v) in reach}
        lowers = {v for v in range(n) if (v, a) in reach and (v, b) in reach}
        j, = [v for v in uppers if all((v, w) in reach for w in uppers)]
        m, = [v for v in lowers if all((w, v) in reach for w in lowers)]
        required.add((a, b, j, m))
    return required


def satisfies(labels, required, allowed):
    return all(tuple(labels[i] for i in q) in allowed for q in required)


def check_cases(n, archive, cases, rows):
    lattices = [(covers, independent_requirements(n, covers)) for _, covers in read_catalog(archive, n)]
    assert len(lattices) == rows, len(lattices)
    labelings = list(permutations(range(n)))
    counts = []
    for allowed in cases:
        solver = LabelingSearch(n, allowed)
        count = 0
        for covers, required in lattices:
            witness = solver.find(covers)
            brute = any(satisfies(labels, required, allowed) for labels in labelings)
            assert (witness is not None) == brute, (covers, allowed)
            if witness is not None:
                assert sorted(witness) == list(range(n))
                assert satisfies(witness, required, allowed)
                count += 1
        counts.append(count)
    return counts


def lean_counts():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="lattice-catalog-check-") as tmp:
        module = Path(tmp) / "OMAStatements" / "S_mo_364816.lean"
        module.parent.mkdir()
        module.write_bytes((here / "statement.lean").read_bytes())
        subprocess.run(["lean", "-R", tmp, "-o", module.with_suffix(".olean"), module],
                       check=True, stdout=subprocess.PIPE)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
        check = subprocess.run(["lean", here / "CatalogCheck.lean"], env=env,
                               check=True, capture_output=True, text=True)
        return json.loads(check.stdout)


def main(archive4, archive5):
    four_cases = [set(product(range(4), repeat=4)), set(), {(0, 1, 2, 3)},
                  {(0, 1, 2, 3), (1, 0, 2, 3)}]
    counts = check_cases(4, archive4, four_cases, 2)
    assert counts == lean_counts() == [2, 1, 1, 2]

    five_cases = [independent_requirements(5, covers) for _, covers in read_catalog(archive5, 5)]
    rng = random.Random(364816)
    pairs = [q for q in permutations(range(5), 4) if q[0] < q[1]]
    for _ in range(32):
        chosen = rng.sample(pairs, rng.randrange(len(pairs) + 1))
        five_cases.append(set(chosen) | {(b, a, j, m) for a, b, j, m in chosen})
    check_cases(5, archive5, five_cases, 5)
    print(f"Four nodes: Python brute force, propagated search and Lean agree on {counts}.")
    print(f"Five nodes: brute force agrees on all {len(five_cases)} allowed-relation inputs.")


if __name__ == "__main__":
    main(*sys.argv[1:])
