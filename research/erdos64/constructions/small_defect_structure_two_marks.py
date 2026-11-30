"""Enumerate minimal two-defect witnesses by the distance between the marks.

The one-defect theorem covers graphs with at most one true mark.
The optional edge cap specializes the census to the apex projection.
"""
import argparse
import time
from collections import defaultdict
from functools import lru_cache
from itertools import combinations

from small_defect_structure_girth import count, isomorphic, refinement, vertices


def distances(graph, root):
    labels = [len(graph)] * len(graph)
    labels[root] = 0
    queue = [root]
    for u in queue:
        for v in vertices(graph[u]):
            if labels[v] == len(graph):
                labels[v] = labels[u] + 1
                queue.append(v)
    return labels


def check(distance, edges=None, vertex_cap=21, merge=True):
    cache = defaultdict(list)
    states = branched = 0

    def visit(graph):
        nonlocal states, branched
        n = len(graph)
        left = distances(graph, 0)
        right = distances(graph, distance)
        if left[distance] < distance:
            return
        degrees = [count(adj) for adj in graph]
        cap = vertex_cap
        if edges is not None:
            excess = sum(max(0, degree - 3) for degree in degrees)
            cap = min(cap, (2 * edges + 2 - excess) // 3)
        if n > cap:
            return
        upper = [cap] * n
        upper[0] = upper[distance] = 2
        for v in vertices(graph[0] | graph[distance]):
            upper[v] = 3
        above = sum(1 << u for u, degree in enumerate(degrees) if degree > 3)
        if any(graph[u] & above for u in vertices(above)):
            return
        if any(degree > limit for degree, limit in zip(degrees, upper)):
            return
        marks = tuple(i in (0, distance) for i in range(n))
        if merge:
            colors = refinement(graph, marks)
            key = tuple(sorted(colors)), sum(degrees)
            if any(isomorphic(graph, colors, other, other_colors)
                   for other, other_colors in cache[key]):
                return
            cache[key].append((graph, colors))
        live = (1 << n) - 1
        states += 1
        deficits = [max(0, 3 - int(marks[u]) - degree) for u, degree in enumerate(degrees)]
        if not any(deficits):
            raise AssertionError(("witness", graph))

        @lru_cache(None)
        def exclusions(u):
            blocked_edge = graph[u] | (1 << u)
            blocked_shared_neighbor = 0

            def paths(v, seen, length):
                nonlocal blocked_edge, blocked_shared_neighbor
                if length in (3, 7, 15):
                    blocked_edge |= 1 << v
                if length in (2, 6, 14):
                    blocked_shared_neighbor |= 1 << v
                if length < 15:
                    for w in vertices(graph[v] & ~seen):
                        paths(w, seen | (1 << w), length + 1)

            paths(u, 1 << u, 0)
            for v in range(n):
                near = min(left[u] + right[v], right[u] + left[v])
                if near + 1 < distance:
                    blocked_edge |= 1 << v
                if near + 2 < distance:
                    blocked_shared_neighbor |= 1 << v
            return blocked_edge, blocked_shared_neighbor

        @lru_cache(None)
        def conflict(u, p, q):
            if min(left[p] + right[q], right[p] + left[q]) + 2 < distance:
                return True

            def paths(v, seen, length):
                if v == q:
                    return length in (2, 6, 14)
                return length < 14 and any(
                    paths(w, seen | (1 << w), length + 1) for w in vertices(graph[v] & ~seen)
                )

            return paths(p, (1 << u) | (1 << p), 0)

        choices = []
        fresh = []
        for u, deficit in enumerate(deficits):
            if not deficit:
                continue
            allowed = live & ~exclusions(u)[0]
            for v in vertices(allowed):
                if degrees[v] >= upper[v] or (degrees[v] >= 3 and graph[v] & above):
                    allowed &= ~(1 << v)
            available = count(allowed)
            # Only two old neighbors can be requested from a connected seed.
            # Rank this vertex by the number of compatible neighborhoods.
            feasible = []
            for k in range(min(deficit, available), -1, -1):
                for picked in combinations(vertices(allowed), k):
                    if all(not conflict(u, p, q) and not (
                        graph[p] >> q & 1 and degrees[p] >= 3 and degrees[q] >= 3
                    ) for p, q in combinations(picked, 2)):
                        feasible.append(picked)
            forced = deficit - len(feasible[0])
            feasible = [choice for choice in feasible if deficit - len(choice) <= cap - n]
            rank = (len(feasible), available - deficit, -deficit, u)
            if forced > cap - n:
                return
            if forced:
                fresh.append((forced, u))
            choices.append((rank, u, deficit, feasible))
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

        if too_many(0, live, cap - n + 1):
            return
        branched += 1
        _, u, need, feasible = min(choices)

        for old in feasible:
            added = need - len(old)
            result = list(graph) + [1 << u] * added
            for v in old:
                result[v] |= 1 << u
                result[u] |= 1 << v
            result[u] |= ((1 << added) - 1) << n
            visit(tuple(result))

    n = distance + 3
    if n <= vertex_cap:
        seed = [0] * n
        path_edges = [(i, i + 1) for i in range(distance)]
        for u, v in path_edges + [(0, distance + 1), (distance, distance + 2)]:
            seed[u] |= 1 << v
            seed[v] |= 1 << u
        visit(tuple(seed))
    return states, branched


def cycle_lengths(graph):
    lengths = set()
    for start in range(len(graph)):
        def cycles(u, used, length):
            if length >= 3 and graph[u] >> start & 1:
                lengths.add(length)
            for v in vertices(graph[u] & ~used):
                if v > start:
                    cycles(v, used | (1 << v), length + 1)

        cycles(start, 1 << start, 1)
    return lengths


def verify_two_defect_example():
    graph = (130, 133, 522, 1044, 1064, 336, 288, 2051, 4192, 98308, 32792,
             24704, 1310976, 280576, 1583104, 67072, 164352, 851968, 143360,
             1196032, 544768)
    degrees = [count(row) for row in graph]
    assert [i for i, degree in enumerate(degrees) if degree == 2] == [0, 6]
    assert degrees.count(3) == 18 and degrees[14] == 4
    assert cycle_lengths(graph) == set(range(3, 22)) - {4, 8}


def verify_endpoint_example():
    """Verify the obstruction to forcing degrees from the four kinds of endpoints."""
    graph = [0] * 21
    chords = [(0, 4), (1, 6), (3, 5), (6, 20), (7, 20), (8, 14), (9, 18), (13, 19)]
    for u, v in [(i, i + 1) for i in range(20)] + chords:
        graph[u] |= 1 << v
        graph[v] |= 1 << u
    lengths = cycle_lengths(graph)
    assert lengths == {3, 5, 6, 7, 9, 10, 11, 12, 14, 15}

    @lru_cache(None)
    def spanning(u, remaining):
        return not remaining or any(
            spanning(v, remaining ^ (1 << v)) for v in vertices(graph[u] & remaining)
        )

    underfull = [u for u, row in enumerate(graph) if u not in (0, 2) and count(row) < 3]
    assert underfull == [10, 11, 12, 15, 16, 17]
    for removed in (0, 1 << 0, 1 << 2, (1 << 0) | (1 << 2)):
        available = ((1 << 21) - 1) ^ removed
        assert all(not spanning(u, available ^ (1 << u)) for u in underfull)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distances", type=int, nargs="*")
    parser.add_argument("--edges", type=int)
    parser.add_argument("--no-merge", action="store_true", help="omit isomorphism pruning")
    parser.add_argument("--cap", type=int, default=21)
    args = parser.parse_args()
    verify_endpoint_example()
    verify_two_defect_example()
    largest_distance = (2 * args.cap) // 3 - 1
    selected = args.distances or range(largest_distance, 1, -1)
    totals = [0, 0]
    for distance in selected:
        if distance < 2 or distance > largest_distance:
            parser.error("distance outside the possible range")
        start = time.monotonic()
        states, branched = check(distance, args.edges, args.cap, not args.no_merge)
        totals[0] += states
        totals[1] += branched
        print("distance", distance, "states", states, "branched", branched,
              "seconds", round(time.monotonic() - start, 2), flush=True)
    print("total states and branched", *totals)
