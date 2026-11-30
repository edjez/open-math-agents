#!/usr/bin/env python3
"""Lower-bound the number of even 8-cycle transits using the binary cycle space."""

from encode import all_cycles
from base_orbits import automorphisms, canonical


def parity_data(graph, cycles):
    cycles = [c for c in cycles if len(c) == 8]
    edges = [(v,w) for v, row in enumerate(graph) for w in row if v < w]
    labels = [0 for _ in edges]
    taps = [0 for _ in graph]
    for i, c in enumerate(cycles):
        for a, b in zip(c, c[1:] + c[:1]):
            labels[edges.index(tuple(sorted((a,b))))] |= 1 << i
        for v in c:
            taps[v] |= 1 << i
    basis = {}
    for word in labels:
        while word:
            high = word.bit_length()
            if high not in basis:
                basis[high] = word
                break
            word ^= basis[high]
    return cycles, basis, taps


def words_from_basis(basis):
    words = [0]
    for row in basis.values():
        words += [word ^ row for word in words]
    assert len(set(words)) == 65536
    return words


def parity_representatives(graph, cycles):
    cycles, basis, _ = parity_data(graph, cycles)
    cycle_id = {c:i for i,c in enumerate(cycles)}
    actions = [[1 << cycle_id[canonical(tuple(p[v] for v in cycle))]
                for cycle in cycles] for p in automorphisms(graph)]
    left = {word for word in words_from_basis(basis) if weight(word) >= 52}
    orbit_sizes = []
    while left:
        point = min(left)
        support = [i for i in range(len(cycles)) if point >> i & 1]
        orbit = {sum(p[i] for i in support) for p in actions}
        assert orbit <= left
        left -= orbit
        orbit_sizes.append((point, len(orbit)))
    return orbit_sizes


def weight(word):
    return bin(word).count("1")


def ten_detours(graph, cycles):
    eight = {c for c in cycles if len(c) == 8}
    total = 0
    for c in cycles:
        if len(c) != 10:
            continue
        for i in range(5):
            walk = c[i:] + c[:i]
            u, v = walk[0], walk[5]
            choices = [(a,b) for a in graph[u] for b in graph[v] if b in graph[a]
                       and a not in c and b not in c and a != b]
            assert len(choices) == 1
            a,b = choices[0]
            assert canonical(walk[:6] + (b,a)) in eight
            assert canonical((u,a,b) + walk[5:]) in eight
            total += 1
    return total


def analyze():
    graph, cycles = all_cycles()
    print("10-cycle opposite pairs with an exterior detour", ten_detours(graph, cycles))
    print("parity orbits", parity_representatives(graph, cycles))
    cycles, basis, taps = parity_data(graph, cycles)
    assert len(basis) == len(edges := [(v,w) for v,row in enumerate(graph) for w in row if v<w]) - 30 + 1 == 16
    words = words_from_basis(basis)
    for singleton in (None, 0, 15):
        offset = taps[singleton] if singleton is not None else 0
        fewest_even = min(len(cycles) - bin(word ^ offset).count("1") for word in words)
        print("singleton",singleton,"fewest even 8-cycles",fewest_even,
              "count at min",sum(len(cycles) - bin(word ^ offset).count("1") == fewest_even for word in words))


if __name__ == "__main__":
    analyze()
