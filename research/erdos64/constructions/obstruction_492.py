"""Integer certificate for the 492-vertex base with offsets (1, 22, 9, 34)."""

from collections import Counter, defaultdict

# Each representative contributes all 41 translates by multiples of twelve.
FAMILIES = (
    (16, (2, 5, 3, 207, 209, 206, 260, 263, 262, 261, 57, 58, 59, 56)),
    (10, (2, 5, 3, 207, 209, 206, 152, 155, 151, 283, 415, 55, 59, 56)),
    (40, (2, 56, 59, 55, 415, 283, 151, 155, 154, 153, 441, 442, 443, 440)),
    (30, (2, 5, 3, 207, 411, 123, 327, 329, 326, 272, 218, 164, 110, 56)),
    (9, (1, 4, 5, 2, 56, 59, 55, 187, 191, 188, 134, 137, 136, 133)),
    (25, (1, 4, 5, 2, 440, 443, 439, 79, 83, 80, 134, 137, 136, 133)),
    (10, (1, 4, 5, 2, 56, 110, 113, 111, 399, 401, 400, 397, 265, 133)),
    (20, (0, 4, 5, 3, 207, 209, 208, 204, 210, 214, 213, 9, 10, 6)),
    (16, (0, 4, 1, 133, 136, 132, 126, 130, 129, 417, 213, 9, 10, 6)),
    (16, (0, 4, 1, 133, 136, 137, 135, 423, 219, 15, 17, 16, 12, 6)),
    (20, (0, 4, 5, 3, 207, 209, 208, 204, 198, 202, 201, 489, 490, 486)),
    (44, (0, 6, 10, 9, 213, 417, 129, 130, 131, 127, 487, 491, 490, 486)),
    (28, (0, 4, 1, 133, 265, 397, 37, 40, 36, 30, 24, 18, 12, 6)),
)


def base_graph():
    graph = [set() for _ in range(492)]

    def join(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for i in range(82):
        sides = (4, 4, 5, 5) if i % 2 == 0 else (4, 5, 5, 4)
        for j, offset in enumerate((1, 22, 9, 34)):
            join(6*i+j, 6*((i+offset) % 82)+j)
            join(6*i+j, 6*i+sides[j])
        join(6*i+4, 6*i+5)
    assert all(len(neighbors) == 3 for neighbors in graph)
    return graph


def verify():
    graph = base_graph()
    weighted = [Counter() for _ in graph]
    parity = [Counter() for _ in graph]
    seen = set()
    for family, (weight, representative) in enumerate(FAMILIES):
        for shift in range(0, 492, 12):
            cycle = [(v+shift) % 492 for v in representative]
            assert len(cycle) == len(set(cycle)) == 14
            edges = frozenset(tuple(sorted((v, cycle[i-1]))) for i, v in enumerate(cycle))
            assert edges not in seen
            seen.add(edges)
            for i, v in enumerate(cycle):
                neighbors = {cycle[i-1], cycle[(i+1) % 14]}
                assert neighbors <= graph[v]
                outside, = graph[v] - neighbors
                weighted[v][outside] += weight
                if family in (0, 8, 9):
                    parity[v][outside] += 1

    # If every cycle has at least five marks pointing outside it, this is
    # a lower bound on their weighted sum. The vertexwise maxima bound it above.
    lower = 5 * 41 * sum(weight for weight, _ in FAMILIES)
    upper = sum(max(weighted[v][w] for w in graph[v]) for v in range(492))
    assert lower == upper
    # Every cycle would then have exactly five outside marks. On the selected
    # three families, the contribution of each vertex has fixed parity.
    odd_vertices = 0
    for v in range(492):
        residues = {parity[v][w] % 2 for w in graph[v]}
        assert len(residues) == 1
        odd_vertices += residues.pop()
    assert odd_vertices % 2 != (3 * 41 * 5) % 2
    return len(seen), lower, odd_vertices


def layer_change(v, w):
    if v % 12 == 10 and w == v + 1:
        return 1
    if w % 12 == 10 and v == w + 1:
        return -1
    return 0


def verify_covers():
    graph = base_graph()
    parity = defaultdict(Counter)
    for family, (_, representative) in enumerate(FAMILIES):
        for shift in range(0, 492, 12):
            cycle = [(v+shift) % 492 for v in representative]
            layer = 0
            for i, v in enumerate(cycle):
                w = cycle[(i+1) % 14]
                if family < 3:
                    outside, = graph[v] - {cycle[i-1], w}
                    parity[v, layer][outside] += 1
                layer += layer_change(v, w)
            assert layer == 0

    odd_vertices = 0
    for (v, _), counts in parity.items():
        possible = {counts[w] % 2 for w in graph[v]}
        assert len(possible) == 1
        odd_vertices += possible.pop()
    assert odd_vertices % 2 != (3 * 41 * 5) % 2

    # A closed walk of total layer change one makes every finite lift connected.
    walk = (0, 6, 10, 9, 213, 214, 215, 211, 79, 439, 443, 440, 2, 5, 4)
    assert all(walk[i-1] in graph[v] for i, v in enumerate(walk))
    assert sum(layer_change(walk[i-1], v) for i, v in enumerate(walk)) == 1
    reachable = {0}
    frontier = [0]
    for v in frontier:
        for w in graph[v] - reachable:
            reachable.add(w)
            frontier.append(w)
    assert len(reachable) == 492
    return odd_vertices


if __name__ == '__main__':
    print('cycles, weighted bound, odd vertices:', *verify())
    print('odd vertices in the integer-layer certificate:', verify_covers())
