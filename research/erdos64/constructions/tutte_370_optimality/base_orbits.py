#!/usr/bin/env python3
"""Check how relabeling the six symbols acts on the 8- and 10-cycles."""

from itertools import combinations, permutations

from tutte_370 import base_cycles, tutte_coxeter


def canonical(cycle):
    index = cycle.index(min(cycle))
    cycle = cycle[index:] + cycle[:index]
    return cycle if cycle[1] < cycle[-1] else cycle[:1] + cycle[:0:-1]


def automorphisms(graph):
    pairs = list(combinations(range(6), 2))
    matchings = [m for m in combinations(pairs, 3) if len(set().union(*m)) == 6]
    pair_id = {p: i for i, p in enumerate(pairs)}
    match_id = {m: 15 + i for i, m in enumerate(matchings)}
    permutations_of_vertices = []
    for p in permutations(range(6)):
        image = {a: tuple(sorted(p[s] for s in a)) for a in pairs}
        permutation = [pair_id[image[a]] for a in pairs] + [
            match_id[tuple(sorted(image[a] for a in m))] for m in matchings]
        assert len(set(permutation)) == len(graph)
        assert all({permutation[w] for w in row} == set(graph[permutation[v]])
                   for v, row in enumerate(graph))
        permutations_of_vertices.append(permutation)
    return permutations_of_vertices


def orbit_sizes():
    graph = tutte_coxeter()
    cycles = sorted(base_cycles(graph), key=lambda c: (len(c), c))
    permutations_of_vertices = automorphisms(graph)
    remaining = {k: {c for c in cycles if len(c) == k} for k in (8, 10)}
    for length, left in remaining.items():
        while left:
            representative = min(left)
            orbit = {canonical(tuple(p[v] for v in representative)) for p in permutations_of_vertices}
            assert orbit <= left
            left -= orbit
            print(f"length {length}: representative index {cycles.index(representative)}, orbit size {len(orbit)}")


if __name__ == "__main__":
    orbit_sizes()
