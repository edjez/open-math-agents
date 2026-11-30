"""Enumerate shortest-pentagon and shortest-hexagon extensions through order 21.

Each partial graph is represented by its tuple of adjacency masks.
Isomorphic states are merged only after an explicit adjacency-preserving
bijection is found. No third-party package is required.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations


CAP = 21


def vertices(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask -= first


def count(mask):
    return bin(mask).count("1")


def refinement(graph, marks):
    colors = marks
    for _ in graph:
        rows = [(color, tuple(sorted(colors[j] for j in vertices(adj))))
                for color, adj in zip(colors, graph)]
        palette = {row: i for i, row in enumerate(sorted(set(rows)))}
        refined = tuple(palette[row] for row in rows)
        if len(set(refined)) == len(set(colors)):
            return tuple(zip(marks, refined))
        colors = refined
    raise AssertionError("refinement did not stabilize")


def isomorphic(graph, colors, other, other_colors):
    candidates = [[j for j, c in enumerate(other_colors) if c == color] for color in colors]
    order = sorted(range(len(graph)), key=lambda i: len(candidates[i]))
    pairs = []

    def extend(used):
        if len(pairs) == len(graph):
            return True
        u = order[len(pairs)]
        for v in candidates[u]:
            if not (used >> v & 1) and all(
                (graph[u] >> a & 1) == (other[v] >> b & 1) for a, b in pairs
            ):
                pairs.append((u, v))
                if extend(used | (1 << v)):
                    return True
                pairs.pop()
        return False

    return extend(0)


def check(girth):
    cache = defaultdict(list)
    states = 0

    def visit(graph, defect):
        nonlocal states
        n = len(graph)
        live = (1 << n) - 1
        marks = tuple((i == defect, defect is None and i < girth) for i in range(n))
        colors = refinement(graph, marks)
        key = (defect is None, tuple(sorted(colors)), sum(map(count, graph)))
        if any(isomorphic(graph, colors, other, other_colors) for other, other_colors in cache[key]):
            return
        cache[key].append((graph, colors))
        states += 1
        deficits = [max(0, 3 - int(i == defect) - count(adj)) for i, adj in enumerate(graph)]
        assert any(deficits), ("witness", girth, graph, defect)

        @lru_cache(None)
        def exclusions(u):
            blocked_edge = graph[u] | (1 << u)
            blocked_shared_neighbor = 0

            def paths(v, seen, length):
                nonlocal blocked_edge, blocked_shared_neighbor
                if length in (3, 7, 15) or 1 <= length <= girth - 2:
                    blocked_edge |= 1 << v
                if length in (2, 6, 14) or 1 <= length <= girth - 3:
                    blocked_shared_neighbor |= 1 << v
                if length < 15:
                    for w in vertices(graph[v] & ~seen):
                        paths(w, seen | (1 << w), length + 1)

            paths(u, 1 << u, 0)
            return blocked_edge, blocked_shared_neighbor

        choices = []
        fresh = []
        for u, deficit in enumerate(deficits):
            if not deficit:
                continue
            allowed = live & ~exclusions(u)[0]
            available = count(allowed)
            if available + CAP - n + int(defect is None) < deficit:
                return
            if available < deficit:
                fresh.append((deficit - available, u))
            choices.append(((available - deficit, available, -deficit, u), u, allowed, deficit))
        fresh.sort(reverse=True)

        def too_many(start, usable, goal):
            if goal <= 0:
                return True
            if sum(w for w, v in fresh[start:] if usable >> v & 1) < goal:
                return False
            for i in range(start, len(fresh)):
                weight, v = fresh[i]
                if usable >> v & 1 and too_many(i + 1, usable & exclusions(v)[1], goal - weight):
                    return True
            return False

        if too_many(0, live, CAP - n + int(defect is None) + 1):
            return
        _, u, allowed, need = min(choices)
        if defect is None and u >= girth:
            visit(graph, u)

        def conflict(p, q):
            def paths(v, seen, length):
                if v == q:
                    return length in (2, 6, 14) or 1 <= length <= girth - 3
                return length < 14 and any(
                    paths(w, seen | (1 << w), length + 1) for w in vertices(graph[v] & ~seen)
                )
            return paths(p, (1 << u) | (1 << p), 0)

        for k in range(min(need, count(allowed)), max(-1, need - (CAP - n) - 1), -1):
            for old in combinations(vertices(allowed), k):
                if any(conflict(p, q) for p, q in combinations(old, 2)):
                    continue
                added = need - k
                result = list(graph) + [1 << u] * added
                for v in old:
                    result[v] |= 1 << u
                    result[u] |= 1 << v
                result[u] |= ((1 << added) - 1) << n
                visit(tuple(result), defect)

    cycle = tuple((1 << ((i - 1) % girth)) | (1 << ((i + 1) % girth)) for i in range(girth))
    visit(cycle, 0)
    visit(cycle, None)
    return states


if __name__ == "__main__":
    for g in (5, 6):
        print("girth", g, "partial graphs", check(g))
