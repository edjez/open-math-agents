"""Find the smallest Klee graph avoiding all dyadic cycle lengths through 16."""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

LIMIT = 16
MASK = (1 << (LIMIT + 1)) - 1
FORBID = sum(1 << n for n in (4,8,16))


@lru_cache(None)
def plus(a,b):
    result = 0
    while a:
        bit = a & -a
        result |= b << (bit.bit_length()-1)
        a -= bit
    return result & MASK


@lru_cache(None)
def orderings(s):
    return sorted(set(permutations(s)))


def make(children):
    # Each child is (external-to-left, external-to-right, left-to-right).
    if plus(plus(children[0][2],children[1][2]),children[2][2]) & FORBID:
        return None
    result = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        direct = plus(children[i][1],children[j][0])
        indirect = plus(plus(children[i][0],children[k][2]),children[j][1])
        result.append(direct | indirect)
    return tuple(sorted(result))


def minimum():
    single = (2,2,2)
    best = {single:1}
    levels = {1:[single]}
    recipes = {single:None}
    for n in range(3,181,2):
        level = []
        for a in sorted(levels):
            for b in sorted(levels):
                c = n-a-b
                if a>b or b>c or c not in levels: continue
                for triple in product(levels[a],levels[b],levels[c]):
                    for children in product(*(orderings(s) for s in triple)):
                        s = make(children)
                        if s is None or s in best: continue
                        best[s] = n
                        recipes[s] = children
                        level.append(s)
                        if all((p<<1)&FORBID == 0 for p in s):
                            return n+1, s, recipes
        if level: levels[n] = level
    raise ValueError('no closing extension within the stated range')


def build(signature, recipes):
    adjacency = []
    def join(i,j):
        assert i != j and j not in adjacency[i]
        adjacency[i].add(j)
        adjacency[j].add(i)
    def realise(ordered):
        key = tuple(sorted(ordered))
        recipe = recipes[key]
        if recipe is None:
            v = len(adjacency)
            adjacency.append(set())
            return (v,v,v)
        children = [realise(child) for child in recipe]
        transits = {}
        for i in range(3):
            j,k = (i+1)%3,(i+2)%3
            join(children[i][2],children[j][1])
            pair = plus(recipe[i][1],recipe[j][0]) | plus(plus(recipe[i][0],recipe[k][2]),recipe[j][1])
            transits[i,j] = transits[j,i] = pair
        for i,j,k in permutations(range(3)):
            if (transits[i,j],transits[i,k],transits[j,k]) == ordered:
                return (children[i][0],children[j][0],children[k][0])
        raise ValueError('requested port order is impossible')
    ends = realise(signature)
    final = len(adjacency)
    adjacency.append(set())
    for v in ends: join(final,v)
    assert all(len(x)==3 for x in adjacency)
    return adjacency


def cycle_counts(adj, limit):
    counts = [0]*(limit+1)
    def dfs(path, used):
        for v in adj[path[-1]]:
            if v == path[0] and len(path)>=3 and path[1]<path[-1]:
                counts[len(path)] += 1
            elif len(path)<limit and v>path[0] and v not in used:
                dfs(path+[v],used|{v})
    for i in range(len(adj)): dfs([i],{i})
    return counts


if __name__=='__main__':
    n,s,recipes = minimum()
    adj = build(s,recipes)
    assert n == len(adj)
    counts = cycle_counts(adj,16)
    assert counts[4] == counts[8] == counts[16] == 0
    out = Path(__file__).with_name("klee120.edges")
    edges = "".join(f"{u} {v}\n" for u,ns in enumerate(adj) for v in sorted(ns) if v>u)
    assert edges == out.read_text()
    print('smallest Klee graph avoiding 4,8,16:',n)
    print('explicit graph counts for lengths 3 through 16:',counts[3:])
