"""Verify the sextet graph's mixed-cell order obstruction and a feasible assignment."""
import json
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import check, read_graph6, verify_cell


def odd_cycles(adj):
    # Each vertex of a shortest odd cycle is opposite a unique edge. Two
    # length-seven, internally disjoint shortest paths go to its endpoints.
    cycles=[]
    for root in range(len(adj)):
        paths={root:(root,)}
        frontier=[root]
        for _ in range(7):
            nxt=[]
            for v in frontier:
                path=paths[v]
                for w in adj[v]:
                    if len(path)>1 and w==path[-2]: continue
                    assert w not in paths
                    paths[w]=path+(w,)
                    nxt.append(w)
            frontier=nxt
        shell=set(frontier)
        for u in frontier:
            for v in adj[u]:
                if v<=u or v not in shell: continue
                p,q=paths[u],paths[v]
                assert set(p[1:]).isdisjoint(q[1:])
                c=p+q[:0:-1]
                if min(c)!=root: continue
                if c[1]>c[-1]: c=(root,)+c[:0:-1]
                cycles.append(c)
    assert len(cycles)==len(set(cycles))
    return sorted(cycles)


def lower():
    adj=read_graph6(HERE.parent/'sextet620.g6')
    cs=odd_cycles(adj)
    assert len(adj)==620 and len(cs)==1984
    used=Counter()
    for c in cs:
        for i,v in enumerate(c):
            e,=set(adj[v])-{c[i-1],c[(i+1)%15]}
            used[v,e]+=1
    assert len(used)==1860 and set(used.values())=={16}
    relation=json.loads((HERE/'cycle-relation.json').read_text())
    assert len(relation)==len(set(i for i,t in relation))
    coeff=Counter()
    for i,t in relation:
        assert 0<=i<len(cs) and t in (1,2)
        c=cs[i]
        for x,y in zip(c,c[1:]+c[:1]):coeff[tuple(sorted((x,y)))]+=t
    assert all(v%3==0 for v in coeff.values())
    residue=(65*sum(t for i,t in relation))%3
    assert residue in (1,2)
    assert 65*1984==16*(6200+4*465)
    print('15-cycles',len(cs),'per omitted port',16,'relation support',len(relation),'residue',residue)
    print('minimum H15',466,'minimum expanded order',7*620+8*466)


if __name__=='__main__':
    lower()
    for order in (7,15):verify_cell(order)
    check('sextet620',HERE/'record.ports')
