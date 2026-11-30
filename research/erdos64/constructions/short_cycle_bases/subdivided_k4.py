"""Replay the once-subdivided K4 window check using the explicit cell graphs."""

from itertools import combinations, combinations_with_replacement, permutations, product

from independent_audit.check import (
    CELLS, FORBIDDEN, cycles_on_assignment, encode_cycle, oriented_profiles,
)


def paths(neighbors, path, stop):
    if path[-1] == stop:
        yield path
        return
    for vertex in neighbors[path[-1]]:
        if vertex >= 0 and vertex not in path:
            yield from paths(neighbors, path + (vertex,), stop)


def check_boundary(neighbors, midpoint, profiles):
    """Test representatives of the four pair orbits fixing the triangle branch 0."""
    triangle_vertices = {0} | {v for edge, v in midpoint.items() if 0 in edge}
    pair_types = [
        (((0, 1), (0, 2)), set(range(6, 18)), set(range(11, 15)), 0),
        (((1, 2), (1, 3)), {3, 5, *range(10, 16)}, {7, 8, 9, 10, 12, 14, 15, 16,
                                                       23, 24, 25, 26, 28}, 2),
        (((0, 1), (1, 2)), {4, 5, *range(8, 18)}, {9, 10, 13, 14, 25, 26}, 0),
        (((0, 1), (2, 3)), set(range(6, 18)), set(range(11, 15)), 0),
    ]
    transits = sorted({(lower, CELLS[kind][0]) for kind, minima in profiles for lower in minima})
    for (first, second), expected_inside, expected_outside, expected_four in pair_types:
        start, stop = midpoint[frozenset(first)], midpoint[frozenset(second)]
        inside = set()
        for path in paths(neighbors, (start,), stop):
            triangles = len(triangle_vertices.intersection(path))
            inside.update(range(len(path) + triangles, len(path) + 2 * triangles + 1))
        assert inside == expected_inside
        cutoff = max(FORBIDDEN) - min(inside) + 1
        outside = {n for n in range(1, cutoff) if not FORBIDDEN.intersection(n + k for k in inside)}
        assert outside == expected_outside
        print(f"{first} to {second}: {sorted(inside)}; exterior {sorted(outside)} or ≥{cutoff}.")
        counts = []
        for count in range(1, 5):
            surviving = 0
            for visits in combinations_with_replacement(transits, count):
                low, high = map(sum, zip(*visits))
                if all(n in outside or n >= cutoff for n in range(low, high + 1)):
                    surviving += 1
            counts.append(surviving)
        assert counts == [0, 0, 0, expected_four]
        print(f"  Admissible visit multisets for one to four exterior vertices: {counts}.")


def main():
    all_profiles = oriented_profiles()
    profiles = [profile for profile in all_profiles if CELLS[profile[0]][0] <= 7]
    midpoint = {
        frozenset(edge): v for v, edge in enumerate(combinations(range(4), 2), start=4)
    }
    neighbors = [[] for _ in range(10)]
    for (u, v), w in midpoint.items():
        neighbors[u].append(w)
        neighbors[v].append(w)
        neighbors[w].extend((u, v, -1))  # -1 marks the third edge leaving this midpoint.

    def subdivided_cycle(vertices):
        circuit = tuple(
            vertex
            for i, v in enumerate(vertices)
            for vertex in (vertices[i - 1], midpoint[frozenset((vertices[i - 1], v))])
        )
        return encode_cycle(neighbors, circuit)

    faces = [subdivided_cycle(face) for face in combinations(range(4), 3)]
    quadrilaterals = [
        subdivided_cycle((0,) + tail)
        for tail in permutations((1, 2, 3))
        if tail[0] < tail[-1]
    ]

    assignments = [{}]
    counts = []
    for face in faces:
        next_assignments = []
        for partial in assignments:
            missing = [v for v, _ in face if v not in partial]
            for extension in product(profiles, repeat=len(missing)):
                assignment = partial | dict(zip(missing, extension))
                if cycles_on_assignment(assignment, [face]):
                    next_assignments.append(assignment)
        assignments = next_assignments
        counts.append(len(assignments))

    for quadrilateral in quadrilaterals:
        assignments = [
            assignment for assignment in assignments
            if cycles_on_assignment(assignment, [quadrilateral])
        ]
        counts.append(len(assignments))

    singleton, triangle = profiles[:2]
    expected = []
    for center in range(4):
        triangle_vertices = {center} | {v for edge, v in midpoint.items() if center in edge}
        expected.append({v: triangle if v in triangle_vertices else singleton for v in range(10)})
    assert len(assignments) == len(expected)
    assert all(assignment in assignments for assignment in expected)
    assert counts == [617, 4133, 2326, 447, 80, 6, 4]
    print(f"Partial assignment counts after the four hexagons and three octagons: {counts}")
    print("Four exact placements, each of order 18: one triangle branch and its three midpoints.")
    check_boundary(neighbors, midpoint, all_profiles)


if __name__ == "__main__":
    main()
