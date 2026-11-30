"""Check the finite leaf reductions and the small cubic cores in surplus3.md."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def right_paths(rows, a, b):
    """Lengths of simple paths with right endpoints in a small incidence graph."""
    def search(v, right, left):
        if v == b:
            yield 2 * len(left)
            return
        for i, row in enumerate(rows):
            if v in row and i not in left:
                for w in row - right:
                    yield from search(w, right | {w}, left | {i})
    return set(search(a, {a}, set()))


def leaf_extensions(rows):
    used = Counter(v for row in rows for v in row)
    return {pair for pair in combinations(sorted(v for v in used if used[v] < 3), 2)
            if all((d + 2) & (d + 1) for d in right_paths(rows, *pair))}


def read_graph(line):
    data = [c - 63 for c in line.strip()]
    n = data.pop(0)
    bits = [(c >> shift) & 1 for c in data for shift in reversed(range(6))]
    graph = [[] for _ in range(n)]
    for (i, j), present in zip(((i, j) for j in range(n) for i in range(j)), bits):
        if present:
            graph[i].append(j)
            graph[j].append(i)
    assert all(len(adj) == 3 for adj in graph)
    return graph


def cycle_masks(graph):
    def extend(root, first, last, mask):
        for v in graph[last]:
            if v == root and last > first:
                yield mask
            if v > root and mask & (1 << v) == 0:
                yield from extend(root, first, v, mask | (1 << v))
    return {mask for root, adj in enumerate(graph) for first in adj if root < first
            for mask in extend(root, first, first, (1 << root) | (1 << first))}


if __name__ == "__main__":
    tree = [{0, 1, 2}, {0, 5, 6}]
    hexagon = tree + [{1, 5, 8}]
    fano = hexagon + [{0, 8, 10}]
    assert leaf_extensions(tree) == {(1, 5), (1, 6), (2, 5), (2, 6)}
    assert leaf_extensions(hexagon) == {(0, 8), (1, 6), (2, 5)}
    assert leaf_extensions(fano) == set()

    pairings = ({(0, 1), (2, 3)}, {(0, 2), (1, 3)}, {(0, 3), (1, 2)})
    pairs = list(combinations(range(4), 2))
    for row_and_column in product(pairings, repeat=8):
        rows, columns = row_and_column[:4], row_and_column[4:]
        assert any((j, k) not in rows[a] and (j, k) not in rows[b]
                   and (a, b) not in columns[j] and (a, b) not in columns[k]
                   for a, b in pairs for j, k in pairs)

    counts = Counter()
    assignments = Counter()
    for line in Path(__file__).with_name("cubic4-14.g6").read_bytes().splitlines():
        graph = read_graph(line)
        n = len(graph)
        counts[n] += 1
        cycles = cycle_masks(graph)
        if n <= 8:
            assert any(bin(c).count("1") in (4, 8) for c in cycles)
        if n < 6:
            continue
        for choice in combinations(range(n), n // 2 - 3):
            marked = sum(1 << v for v in choice)
            if any(w in choice for v in choice for w in graph[v]):
                continue
            assignments[n] += 1
            assert any(bin(c & ~marked).count("1") in (2, 4, 8) for c in cycles)
    assert counts == {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509}
    print("Core orders, connected cubic graphs, independent-set choices")
    print([(n, counts[n], assignments[n]) for n in sorted(assignments)])
