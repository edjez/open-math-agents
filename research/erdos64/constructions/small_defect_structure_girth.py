"""Check the shortest-cycle cases for the one-defect lemma through order 21.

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


def check(girth, triangle_distance=None, cubic=False):
    cache = defaultdict(list)
    states = branched = 0

    def visit(graph, defect):
        nonlocal states, branched
        n = len(graph)
        degrees = [count(adj) for adj in graph]
        upper = [CAP] * n
        above = 0
        if cubic:
            upper = [3] * n
        if triangle_distance is not None:
            # In a vertex- and then edge-minimal witness every neighbor of
            # the true defect is cubic. Deleting a defect triangle forces
            # the two exterior neighbors to be cubic as well.
            upper[defect] = 2
            capped = graph[defect]
            near = list(vertices(capped))
            if len(near) == 2 and graph[near[0]] >> near[1] & 1:
                capped |= (graph[near[0]] | graph[near[1]]) & ~(1 << defect)
            for i in vertices(capped):
                upper[i] = 3
            above = sum(1 << i for i, d in enumerate(degrees) if d > 3 - int(i == defect))
            if any(graph[i] & above for i in vertices(above)):
                return
            sphere = reached = 1 << defect
            for _ in range(triangle_distance):
                following = 0
                for i in vertices(sphere):
                    if any(graph[i] & graph[j] for j in vertices(graph[i])):
                        return
                    following |= graph[i]
                sphere = following & ~reached
                reached |= sphere
        if any(d > bound for d, bound in zip(degrees, upper)):
            return
        live = (1 << n) - 1
        marks = tuple((i == defect, defect is None and i < girth) for i in range(n))
        colors = refinement(graph, marks)
        key = (defect is None, tuple(sorted(colors)), sum(map(count, graph)))
        if any(isomorphic(graph, colors, other, other_colors) for other, other_colors in cache[key]):
            return
        cache[key].append((graph, colors))
        states += 1
        deficits = [max(0, 3 - int(i == defect) - count(adj)) for i, adj in enumerate(graph)]
        if not any(deficits):
            raise AssertionError(("witness", girth, graph, defect))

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

        @lru_cache(None)
        def conflict(u, p, q):
            def paths(v, seen, length):
                if v == q:
                    return length in (2, 6, 14) or 1 <= length <= girth - 3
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
                        triangle_distance is not None and graph[p] >> q & 1 and degrees[p] >= 3 and degrees[q] >= 3
                    ) for p, q in combinations(picked, 2)):
                        feasible.append(picked)
            forced = deficit - len(feasible[0])
            feasible = [choice for choice in feasible if deficit - len(choice) <= CAP - n]
            rank = (len(feasible), available - deficit, -deficit, u)
            if forced > CAP - n + int(defect is None):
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

        if too_many(0, live, CAP - n + int(defect is None) + 1):
            return
        branched += 1
        _, u, need, feasible = min(choices)
        if defect is None and u >= girth:
            visit(graph, u)

        for old in feasible:
            added = need - len(old)
            result = list(graph) + [1 << u] * added
            for v in old:
                result[v] |= 1 << u
                result[u] |= 1 << v
            result[u] |= ((1 << added) - 1) << n
            visit(tuple(result), defect)

    cycle = tuple((1 << ((i - 1) % girth)) | (1 << ((i + 1) % girth)) for i in range(girth))
    if cubic:
        visit(cycle, -1)
    elif triangle_distance is None:
        visit(cycle, 0)
        visit(cycle, None)
    else:
        graph = list(cycle)
        endpoint = 0
        for _ in range(triangle_distance):
            new = len(graph)
            graph[endpoint] |= 1 << new
            graph.append(1 << endpoint)
            endpoint = new

        def leaf(at):
            new = len(graph)
            graph[at] |= 1 << new
            graph.append(1 << at)
            return new

        leaf(1)
        leaf(2)
        if triangle_distance > 0 and triangle_distance != 2:
            second = leaf(endpoint)
            if triangle_distance >= 4:
                leaf(endpoint - 1)
                leaf(second)
                leaf(second)
        if len(graph) <= CAP:
            visit(tuple(graph), endpoint)
    return states, branched


if __name__ == "__main__":
    counts = [check(5), check(6), check(3, cubic=True)]
    print("pentagon, hexagon, cubic triangle", counts, flush=True)
    triangle_counts = [check(3, triangle_distance=d) for d in range(CAP - 2)]
    print("triangle case by distance", triangle_counts)
    total = tuple(map(sum, zip(*(counts + triangle_counts))))
    print("total distinct states, states requiring expansion", total)
    if total != (9730, 4626):
        raise AssertionError("unexpected search counts")
