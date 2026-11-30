from itertools import combinations
import json
from ortools.sat.python import cp_model

def maximum(vertices,edges,blocks=()):
    m=cp_model.CpModel()
    chosen={v:m.new_bool_var(str(v)) for v in vertices}
    for u,v in edges:m.add(chosen[u]+chosen[v]<=1)
    for block in blocks:
        indices={v:i for i,v in enumerate(block)}
        masks=[(1<<indices[u]) | (1<<indices[v]) for u,v in edges if u in indices and v in indices]
        cap=max(mask.bit_count() for mask in range(1<<len(block)) if all(mask&e!=e for e in masks))
        m.add(sum(chosen[v] for v in block)<=cap)
    m.maximize(sum(chosen.values()))
    s=cp_model.CpSolver();s.parameters.num_workers=1
    assert s.solve(m)==cp_model.OPTIMAL
    return int(s.objective_value)

def check(n,edges,d):
    degree=[sum(v in e for e in edges) for v in range(n)]
    holes=[(v,j) for v in range(n) for j in range(d-degree[v])]
    vs={(0,i,v) for i in range(d-2) for v in range(n)}
    es={((0,i,u),(0,i,v)) for i in range(d-2) for u,v in edges}
    blocks=[]
    for v,j in holes:
        l=[(1,v,j,0,k) for k in range(d)]
        r=[(1,v,j,1,k) for k in range(d)]
        h=(2,v,j)
        blocks.append(l+r+[h]);vs.update(l+r+[h])
        es.update((u,w) for i,u in enumerate(l) for k,w in enumerate(r) if (i,k)!=(0,0))
        es.update([(l[0],h),(r[0],h)])
        es.update((h,(0,i,v)) for i in range(d-2))
    adj={v:set() for v in vs}
    for u,v in es:adj[u].add(v);adj[v].add(u)
    assert all(len(N)==d for N in adj.values()) and all(not (adj[u]&adj[v]) for u,v in es)
    a=maximum(range(n),edges);out=maximum(vs,es,blocks);assert out==(d-2)*a+len(holes)*d
    return {'n':n,'edges':edges,'d':d,'size':len(vs),'alpha_input':a,'alpha_output':out}
graphs=[(1,[]),(2,[(0,1)]),(4,[(0,1),(1,2),(2,3)]),(4,[(0,1),(0,2),(0,3)]),(5,[(0,1),(1,2),(2,3),(3,4),(0,4)])]
print(json.dumps([check(n,e,d) for n,e in graphs for d in (3,4,5)],indent=2))
