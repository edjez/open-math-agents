"""Count unavoidable 64-cycle projections in mixed expansions of three published cubic bases."""
from collections import Counter
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify import read_graph6


def make_moore_bases():
    # The permutation and the eight factual inter-tree orbit records are
    # from Appendix B of Exoo and Kolokolnikov, arXiv:2611.09000v1.
    data = json.loads((HERE/'moore-data.json').read_text())
    permutation, slots = data['g0'], data['slots']
    assert sorted(permutation) == list(range(190))
    leaf_orbits, covered = [], set()
    for leaf in range(94,190):
        if leaf in covered: continue
        orbit, v = [], leaf
        while v not in covered:
            orbit.append(v)
            covered.add(v)
            v = permutation[v]
        assert v == leaf and len(orbit)==12
        leaf_orbits.append(orbit)
    assert len(leaf_orbits)==8
    edges=set()
    for offset in (0,190):
        for v in range(1,190):
            parent=0 if v<4 else (v-2)//2
            edges.add((offset+parent,offset+v))
    for i,j,offset,k,shift in slots:
        for t,v in enumerate(leaf_orbits[i]):
            for orbit,delta in ((j,offset),(k,shift)):
                w=leaf_orbits[orbit][(t+delta)%12]
                edges.add((v,190+w))
    def adjacency(vertices, es):
        order={v:i for i,v in enumerate(vertices)}
        adj=[set() for _ in order]
        for v,w in es:
            adj[order[v]].add(order[w])
            adj[order[w]].add(order[v])
        return [sorted(row) for row in adj]
    removed={0,1,2,3,190,191,192,193}
    closed={(u,v) for u,v in edges if u not in removed and v not in removed}
    closed.update({(4,197),(5,196),(6,199),(7,198),(8,195),(9,194)})
    return {372: adjacency(sorted(set(range(380))-removed),closed),
            380: adjacency(range(380),edges)}


def bound(adj):
    n=len(adj)
    assert all(len(ns)==3 and v not in ns and all(v in adj[w] for w in ns)
               for v,ns in enumerate(adj))
    reached={0}
    stack=[0]
    while stack:
        for w in adj[stack.pop()]:
            if w not in reached:
                reached.add(w)
                stack.append(w)
    assert len(reached)==n
    omitted=Counter()
    cycle_count=0
    # Enumerate paths out to radius seven. In a graph of girth fourteen a
    # collision at a smaller depth or with intersecting path interiors
    # would supply a shorter cycle; explicitly check both properties.
    for root in range(n):
        layer=[(root,)]
        distances={root:0}
        for level in range(1,8):
            paths={}
            next_layer=[]
            for path in layer:
                for w in adj[path[-1]]:
                    if len(path)>1 and w==path[-2]: continue
                    assert w not in distances
                    new=path+(w,)
                    if level < 7: assert w not in paths
                    paths.setdefault(w,[]).append(new)
                    next_layer.append(new)
            distances.update((v,level) for v in paths)
            layer=next_layer
        for antipode,paths_out in paths.items():
            if antipode<=root: continue
            for i,left in enumerate(paths_out):
                for right in paths_out[i+1:]:
                    assert set(left[1:-1]).isdisjoint(right[1:-1])
                    cycle=left+right[-2:0:-1]
                    # A cycle is encountered at seven unordered antipodes.
                    # Select only the pair containing the smallest vertex.
                    if min(cycle)!=root: continue
                    cycle_count+=1
                    for j,v in enumerate(cycle):
                        unused=set(adj[v])-{cycle[j-1],cycle[(j+1)%14]}
                        assert len(unused)==1
                        omitted[v,unused.pop()]+=1
    assert sum(omitted.values())==14*cycle_count
    budget=sum(max(omitted[v,w] for w in adj[v]) for v in range(n))
    return cycle_count,budget,max(0,cycle_count-budget//5)


if __name__=='__main__':
    graphs=make_moore_bases()
    graphs[384]=read_graph6(HERE/'k3_g14_n384.g6')
    expected={372:(2304,11136,77),380:(2304,11200,64),384:(2832,13536,125)}
    for n,g in sorted(graphs.items()):
        result=bound(g)
        assert result==expected[n]
        print(n,*result)
