"""Check a mixed H7/H15 construction using only Python's standard library."""
from collections import Counter
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def read_graph6(path):
    data = path.read_bytes().strip()
    assert data[0] == 126 and data[1] != 126
    n = sum((data[i + 1] - 63) << (12 - 6 * i) for i in range(3))
    assert len(data) == 4 + (n * (n - 1) // 2 + 5) // 6
    adj = [[] for _ in range(n)]
    for y in range(n):
        for x in range(y):
            bit = y * (y - 1) // 2 + x
            if ((data[4 + bit // 6] - 63) >> (5 - bit % 6)) & 1:
                adj[x].append(y)
                adj[y].append(x)
    assert all(len(row) == 3 and row == sorted(row) for row in adj)
    return adj


def cell(order):
    # Ports u,v,w have indices 0,1,2 in the seven-vertex copy.
    edges = [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
    ports = (0,1,2)
    if order == 15:
        edges += [(x+7,y+7) for x,y in edges] + [(1,8),(2,14),(14,9)]
        ports = (14,7,0)
    adj = [set() for _ in range(order)]
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(a) == 3 - (i in ports) for i,a in enumerate(adj))
    return adj, ports


def paths(adj, start, end):
    witnesses = {}
    def visit(path):
        for v in adj[path[-1]]:
            if v == end:
                if start != end or len(path) >= 3:
                    length = len(path)
                    witnesses.setdefault(length, path + [v])
            elif v not in path:
                visit(path + [v])
    visit([start])
    return witnesses


def verify_cell(n):
    adj, ports = cell(n)
    lengths = set().union(*(paths(adj,v,v) for v in range(n)))
    assert not any(k & (k-1) == 0 for k in lengths)
    arms = (1,2,2) if n == 7 else (1,3,3)
    for a,b in combinations(range(3),2):
        # These path lengths include one outgoing joining edge.
        transit = {k+1 for k in paths(adj,ports[a],ports[b])}
        assert transit == set(range(arms[a]+arms[b], n+1))
    return sorted(lengths)


def check(stem, ports_path=None):
    adj = read_graph6(HERE / (stem+'.g6'))
    types = list(map(int,(HERE / (ports_path or stem+'.ports')).read_text().split()))
    assert len(types) == len(adj) and all(t in range(6) for t in types)
    orders = [15 if t < 3 else 7 for t in types]
    arms = [{w:(1 if j == t%3 else 3 if t<3 else 2)
             for j,w in enumerate(ns)} for ns,t in zip(adj,types)]
    w_adj = [[(v,arms[u][v]+arms[v][u]) for v in ns] for u,ns in enumerate(adj)]
    # Delete one edge, find a shortest path between its endpoints, restore.
    # Positive edge costs give a simple path. Minimize over all deleted edges.
    best = 10**9
    first128 = None
    for u,ns in enumerate(w_adj):
        for v,cost in ns:
            if u>=v: continue
            dist = {u:0}
            prev = {}
            queue = [(0,u)]
            while queue:
                d,x = heappop(queue)
                if dist[x] != d: continue
                if x == v:
                    best = min(best,d+cost)
                    p = [x]
                    while p[-1] != u: p.append(prev[p[-1]])
                    top = sum(orders[z] for z in p)
                    if d+cost <= 128 <= top:
                        first128 = (p,d+cost,top)
                    break
                for y,w in w_adj[x]:
                    if x == u and y == v: continue
                    if d+w < dist.get(y,10**9):
                        dist[y] = d+w
                        prev[y] = x
                        heappush(queue,(d+w,y))
    assert best > 64 and first128 is not None
    print('gadgets',dict(Counter(orders)), 'vertices',sum(orders),
          'minimum crossing cycle',best, 'smallest dyadic cycle',128)
    print('example base cycle lifting to 128, with interval',first128)


if __name__ == '__main__':
    for n in (7,15): print('internal',n,verify_cell(n))
    check(sys.argv[1] if len(sys.argv)>1 else 'sextet620', sys.argv[2] if len(sys.argv)>2 else None)
