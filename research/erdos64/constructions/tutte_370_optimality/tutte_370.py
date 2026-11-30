"""Verify the 370-vertex witness for f(5) using the standard library."""

from itertools import combinations
from pathlib import Path
from verify import cell, paths, read_graph6, verify_cell


TYPES = (0, 5, 1, 1, 0, 5, 2, 0, 2, 4, 5, 4, 1, 0, 2,
         2, 0, 5, 5, 2, 1, 0, 1, 3, 5, 1, 0, 2, 0, 4)


def tutte_coxeter():
    pairs = list(combinations(range(6), 2))
    matchings = [m for m in combinations(pairs, 3) if len(set().union(*m)) == 6]
    graph = [[] for _ in range(len(pairs) + len(matchings))]
    for i, matching in enumerate(matchings, start=15):
        for pair in matching:
            j = pairs.index(pair)
            graph[i].append(j)
            graph[j].append(i)
    return [sorted(row) for row in graph]


def base_cycles(graph):
    def extend(path, seen):
        for v in graph[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield tuple(path)
            elif v > path[0] and v not in seen:
                yield from extend(path + [v], seen | {v})
    for root in range(len(graph)):
        yield from extend([root], {root})


def expansion(base):
    graph, transits = [], []
    attachments = {}
    for v, (neighbors, kind) in enumerate(zip(base, TYPES)):
        order = 15 if kind < 3 else 7
        inside, ports = cell(order)
        offset = len(graph)
        graph.extend({offset + j for j in row} for row in inside)
        special = neighbors[kind % 3]
        ordered = [special] + [w for w in neighbors if w != special]
        for w, port in zip(ordered, ports):
            attachments[v, w] = port + offset
        local = {}
        for a, b in combinations(range(3), 2):
            choices = paths(inside, ports[a], ports[b])
            local[ordered[a], ordered[b]] = {
                n + 1: [offset + i for i in p] for n, p in choices.items()}
            local[ordered[b], ordered[a]] = {
                n + 1: [offset + i for i in reversed(p)] for n, p in choices.items()}
        transits.append(local)
    for (v, w), endpoint in attachments.items():
        graph[endpoint].add(attachments[w, v])
    return graph, transits


def graph6(graph):
    n = len(graph)
    assert 63 <= n < 258048
    header = [126, 63 + (n >> 12), 63 + ((n >> 6) & 63), 63 + (n & 63)]
    bits = [int(x in graph[y]) for y in range(n) for x in range(y)]
    bits.extend([0] * (-len(bits) % 6))
    body = [63 + sum(bit << (5 - k) for k, bit in enumerate(bits[i:i+6]))
            for i in range(0, len(bits), 6)]
    return bytes(header + body) + b'\n'


def verify():
    for n in (7, 15):
        verify_cell(n)
    base = tutte_coxeter()
    graph, transits = expansion(base)
    assert len(graph) == 370 and all(len(row) == 3 for row in graph)
    assert all(v != w and v in graph[w] for v, row in enumerate(graph) for w in row)
    seen, stack = {0}, [0]
    while stack:
        for w in graph[stack.pop()] - seen:
            seen.add(w)
            stack.append(w)
    assert len(seen) == len(graph)
    stored = Path(__file__).with_name('tutte_370.g6')
    assert graph6(graph) == stored.read_bytes()
    assert read_graph6(stored) == [sorted(row) for row in graph]
    shortest, count, witness = len(graph), 0, None
    for cycle in base_cycles(base):
        count += 1
        visits = [transits[v][cycle[i-1], cycle[(i+1) % len(cycle)]]
                  for i, v in enumerate(cycle)]
        low = sum(min(options) for options in visits)
        shortest = min(shortest, low)
        if witness is None and low <= 64 <= sum(max(options) for options in visits):
            excess = 64 - low
            witness = []
            for options in visits:
                increment = min(excess, max(options) - min(options))
                witness.extend(options[min(options) + increment])
                excess -= increment
            assert excess == 0 and len(set(witness)) == len(witness) == 64
            assert all(witness[i-1] in graph[v] for i, v in enumerate(witness))
    assert shortest == 33 and witness is not None
    print(f'{count} base cycles, shortest crossing {shortest}, 370 vertices, 555 edges')
    print('64-cycle:', *witness)


if __name__ == '__main__':
    verify()
