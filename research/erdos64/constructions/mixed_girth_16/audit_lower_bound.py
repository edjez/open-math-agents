"""Rebuild the Poláček lower-bound certificate from graph6, using only Python."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path


def read_base(path):
    data = path.read_bytes().strip()
    assert data[0] == 126 and all(63 <= c <= 126 for c in data[1:])
    n = ((data[1] - 63) << 12) | ((data[2] - 63) << 6) | (data[3] - 63)
    assert n == 702 and len(data) == 4 + (n * (n - 1) // 2 + 5) // 6
    bits = ((c - 63) >> shift & 1 for c in data[4:] for shift in range(5, -1, -1))
    neighbors = [set() for _ in range(n)]
    for v in range(n):
        for u in range(v):
            if next(bits):
                neighbors[u].add(v)
                neighbors[v].add(u)
    assert not any(bits) and all(len(row) == 3 for row in neighbors)
    return neighbors


def short_paths(neighbors, path):
    if path[-1] > path[0]:
        yield path
    if len(path) < 9:
        for v in neighbors[path[-1]]:
            if v not in path:
                yield from short_paths(neighbors, path + (v,))


def canonical_cycle(path, reverse_path):
    cycle = path + reverse_path[-2:0:-1]
    start = cycle.index(min(cycle))
    cycle = cycle[start:] + cycle[:start]
    return min(cycle, cycle[:1] + cycle[:0:-1])


def antipodal_cycles(neighbors):
    # A shorter cycle would split into two paths of at most eight edges,
    # at least one shorter than eight, with the same endpoints.
    cycles = Counter()
    theta_candidates = []
    for start in range(len(neighbors)):
        by_end = defaultdict(list)
        for path in short_paths(neighbors, (start,)):
            by_end[path[-1]].append(path)
        for paths in by_end.values():
            assert len(paths) <= 3
            group = []
            for left, right in combinations(paths, 2):
                assert len(left) == len(right) == 9
                assert set(left[1:-1]).isdisjoint(right[1:-1])
                cycle = canonical_cycle(left, right)
                cycles[cycle] += 1
                group.append(cycle)
            if len(group) == 3:
                theta_candidates.append(group)
    assert len(cycles) == 9828 and set(cycles.values()) == {8}
    return cycles, theta_candidates


def main():
    neighbors = read_base(Path(__file__).resolve().parents[1] / 'polacek702.g6')
    cycles, theta_candidates = antipodal_cycles(neighbors)
    omitted = {
        cycle: [(v, (neighbors[v] - {cycle[i - 1], cycle[(i + 1) % 16]}).pop())
                for i, v in enumerate(cycle)]
        for cycle in cycles
    }
    frequency = Counter(port for ports in omitted.values() for port in ports)
    assert Counter(frequency.values()) == {64: 351, 72: 702, 80: 1053}
    selected = {c for c, ports in omitted.items() if sum(frequency[p] == 72 for p in ports) % 2 == 0}
    incidence = Counter(p for c in selected for p in omitted[c])
    assert len(selected) == 4212
    assert len(incidence) == 3 * len(neighbors) and set(incidence.values()) == {32}

    thetas = [triple for triple in theta_candidates if all(c in selected for c in triple)]
    repetitions = Counter(c for triple in thetas for c in triple)
    assert len(thetas) == 2808 and repetitions.keys() == selected
    assert set(repetitions.values()) == {2}
    for triple in thetas:
        counts = Counter(p for c in triple for p in omitted[c])
        for v in {v for v, _ in counts}:
            # H7 has two odd minima and H15 has none. The three coefficients
            # agree mod two at each vertex, so this theta has even total.
            assert len({counts[v, w] % 2 for w in neighbors[v]}) == 1

    # Every 16-cycle has an upper endpoint at least 16*7, so avoidance
    # of 64 forces its minimum to be at least 65, or 66 if even.
    # The three minima at each vertex sum to 10 for H7 and 14 for H15.
    minimum_even = len(thetas) // 2
    extra = 65 * len(selected) + minimum_even - 32 * 10 * len(neighbors)
    minimum_h15 = (extra + 4 * 32 - 1) // (4 * 32)
    lower_bound = 7 * len(neighbors) + 8 * minimum_h15
    assert minimum_h15 == 395 and lower_bound == 8074
    print(f'Girth 16, {len(cycles)} shortest cycles, {len(selected)} selected, 32 per omitted incidence.')
    print(f'{len(thetas)} parity triples, two per selected cycle, at least {minimum_even} even minima.')
    print(f'At least {minimum_h15} H15 cells and {lower_bound} expanded vertices.')


if __name__ == '__main__':
    main()
