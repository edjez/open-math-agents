#!/usr/bin/env python3
"""Recompute the finite coverage data used by the lower-bound certificates."""

from collections import Counter
from pathlib import Path
import sys

from base_orbits import automorphisms, canonical
from cycle_parity import parity_data, parity_representatives, ten_detours, weight, words_from_basis
from encode import all_cycles


def coverage():
    graph, cycles = all_cycles()
    sizes = Counter(map(len, cycles))
    assert min(sizes) == 8 and sizes[8] == 90 and sizes[10] == 72
    symmetries = automorphisms(graph)
    eight, basis, singleton_offsets = parity_data(graph, cycles)
    assert len({canonical(tuple(p[v] for v in eight[0])) for p in symmetries}) == len(eight)
    omitted_counts = Counter()
    for cycle in eight:
        for i, v in enumerate(cycle):
            omit, = set(graph[v]) - {cycle[i - 1], cycle[(i + 1) % len(cycle)]}
            omitted_counts[v, omit] += 1
    assert omitted_counts == Counter({(v,w):8 for v,row in enumerate(graph) for w in row})
    words = words_from_basis(basis)

    # Each row is ordered as counts of 15-, 7-, 3- and 1-vertex cells.
    candidates = []
    for a in range(31):
        for b in range(31 - a):
            for c in range(31 - a - b):
                d = 30 - a - b - c
                if 15*a + 7*b + 3*c + d > 369:
                    continue
                total = 8*(14*a + 10*b + 6*c + 3*d)
                if total >= 33*90:
                    candidates.append(((a,b,c,d), total))
    assert candidates and max(h[3] for h, _ in candidates) == 1
    offsets = [0, *singleton_offsets]
    even_minimum = min(90 - max(weight(word ^ x) for word in words) for x in offsets)
    assert even_minimum == 30
    survivors = [(h, total) for h,total in candidates if total >= 33*90 + even_minimum]
    assert set(survivors) == {((19,11,0,0),3008), ((20,9,1,0),3008)}
    eligible = [word for word in words if 90 - weight(word) <= 38]
    assert len(eligible) == 4086
    orbits = parity_representatives(graph, cycles)
    assert len(orbits) == 11 and sum(n for _,n in orbits) == len(eligible)
    return graph, cycles, orbits, survivors


def spectra():
    # These are exactly the four retained signatures in the enumerated library.
    sys.path.insert(0, str(Path(__file__).resolve().parent / "cells"))
    from verify_roots import check_root, verify
    verify()
    expected = {(4, (12,12,12)), (8, (240,248,248)), (8, (248,248,248)),
                (16, (65472,65520,65520))}
    checked = set()
    rows = Path(__file__).with_name("cells") / "census.log"
    for line in rows.read_text().splitlines():
        fields = line.split()
        if fields[0] == "root":
            n, record, root = int(fields[1]), fields[3], int(fields[4])
            checked.add((n, tuple(sorted(check_root(record, root)))))
    assert checked == expected
    # Triangle {2,3}, two 7-cells, and the 15-cell. Bit t records transit t.
    for n, histogram in checked:
        ranges = {(i,j) for i,j in [(2,3), (3,7), (4,7), (4,15), (6,15)]
                  if 0 < i <= j < n}
        assert all(x in {sum(1 << e for e in range(i, j+1)) for i,j in ranges}
                   for x in histogram)


if __name__ == "__main__":
    _, cycles, orbits, survivors = coverage()
    spectra()
    print("cycles", dict(sorted(Counter(map(len, cycles)).items())))
    print("all-long histograms", survivors)
    print("parity orbit sizes", [n for _,n in orbits])
    print("opposite-pair detours", ten_detours(all_cycles()[0], cycles))
