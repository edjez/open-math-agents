"""Search possible endpoint neighborhoods of a longest path of fixed order."""
from functools import lru_cache
from itertools import combinations
from math import comb
import sys


def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def endpoints(adj):
    n = len(adj)
    paths = [tuple(range(n))]
    seen = set(paths)
    end_paths = {}
    for p in paths:
        for seq in (p, p[::-1]):
            u = seq[0]
            end_paths[u] = seq
            for i in range(2, n):
                if adj[u] >> seq[i] & 1:
                    rotated = seq[i-1::-1] + seq[i:]
                    key = min(rotated, rotated[::-1])
                    if key not in seen:
                        seen.add(key)
                        paths.append(key)
    return end_paths


def bad_ends(adj, u):
    ends = 0
    def walk(v, visited, d):
        nonlocal ends
        if d in (3, 7, 15):
            ends |= 1 << v
        if d < 15:
            for w in vertices(adj[v] & ~visited):
                walk(w, visited | (1 << w), d + 1)
    walk(u, 1 << u, 0)
    return ends


def run(n, root):
    calls = 0
    @lru_cache(None)
    def visit(adj):
        nonlocal calls
        calls += 1
        best = None
        for u in endpoints(adj):
            need = (2 if u == root else 3) - bin(adj[u]).count("1")
            if need <= 0:
                continue
            eligible = ((1 << n)-1) & ~((1 << u) | adj[u] | bad_ends(adj, u))
            count = comb(bin(eligible).count("1"), need)
            if best is None or count < best[0]:
                best = (count, u, need, eligible)
            if count == 0:
                return True
        if best is None:
            print("unresolved", n, root, adj, flush=True)
            return False
        _, u, need, eligible = best
        for chosen in combinations(vertices(eligible), need):
            new = list(adj)
            for v in chosen:
                if len(chosen) > 1 and bad_ends(new,u) >> v & 1:
                    break
                new[u] |= 1 << v
                new[v] |= 1 << u
            else:
                if not visit(tuple(new)):
                    return False
        return True
    adj = tuple(((1 << i) >> 1) | ((2 << i) & ((1 << n)-1)) for i in range(n))
    ok = visit(adj)
    return ok, calls


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        for root in range((n+1)//2):
            ok, calls = run(n, root)
            print(n, root, ok, calls, flush=True)
