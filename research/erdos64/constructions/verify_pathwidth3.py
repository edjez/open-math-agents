"""Enumerate the prefixes of a width-three vertex-separation ordering."""
from collections import Counter
from itertools import combinations


def subsets(seq):
    for size in range(len(seq)+1):
        yield from combinations(seq,size)


def forbidden_new_cycle(adj, neighbors):
    def old_path(x, y, seen):
        if x == y:
            return len(seen)-1 in (2,6)
        if len(seen) == 7:
            return False
        return any(old_path(v,y,seen|{v}) for v in adj[x] if v not in seen)
    return any(old_path(x,y,{x}) for x,y in combinations(neighbors,2))


def enumerate_prefixes(adj, frontier, counts):
    n = len(adj)
    counts[n] += 1
    assert n <= 10, 'an admissible prefix reached eleven vertices'
    for neighbors in subsets(frontier):
        if forbidden_new_cycle(adj,neighbors):
            continue
        graph = [set(ns) for ns in adj] + [set(neighbors)]
        for v in neighbors:
            graph[v].add(n)
        boundary = frontier + (n,)
        forced = tuple(v for v in boundary if len(graph[v]) < 3)
        optional = tuple(v for v in boundary if len(graph[v]) >= 3)
        for extra in subsets(optional):
            keep = forced + extra
            if len(keep) > 3:
                continue
            assert keep, 'a nonempty minimum-degree-three graph was completed'
            enumerate_prefixes(graph,keep,counts)


if __name__ == '__main__':
    counts = Counter()
    enumerate_prefixes([],(),counts)
    result = [counts[i] for i in range(12)]
    assert result == [1,1,2,8,16,24,24,24,72,144,144,0]
    print('width-three admissible prefix histories:', result)
