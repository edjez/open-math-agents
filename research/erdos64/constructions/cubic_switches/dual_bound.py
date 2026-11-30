"""Find an exact integer certificate excluding the all-long case on selected cycles."""
import argparse
import json
from pathlib import Path
from certify import decode_graph6, graph_cycles


def visits(g,c):
    for k,v in enumerate(c):
        w,=set(g[v])-{c[k-1],c[(k+1)%len(c)]}
        yield v,g[v].index(w)


def costs(t,j):
    if t==7:return 1
    if t==6:return 2
    if t<3:return 4+2*(t==j)
    return 3+(t-3==j)


ORDERS=(15,15,15,7,7,7,3,1)


def check(g,dual):
    scale=dual["scale"]
    assert isinstance(scale,int) and scale>0
    score=[[0]*8 for v in g]
    mass=0
    for c,w in dual["weights"]:
        assert isinstance(w,int) and w>0 and len(c)==len(set(c)) and len(c)>=3
        assert all(0<=v<len(g) and c[j-1] in g[v] for j,v in enumerate(c))
        mass+=w
        for v,j in visits(g,c):
            for t in range(8):score[v][t]+=w*costs(t,j)
    return 33*mass+sum(min(scale*ORDERS[t]-s for t,s in enumerate(row)) for row in score)


def solve(record,limit):
    from ortools.linear_solver import pywraplp
    g=decode_graph6(record)
    cycles=list(graph_cycles(g,limit))
    solver=pywraplp.Solver.CreateSolver("GLOP")
    weights=[solver.NumVar(0,solver.infinity(),f"w{i}") for i in range(len(cycles))]
    lower=[solver.NumVar(-solver.infinity(),solver.infinity(),f"m{v}") for v in range(len(g))]
    terms=[[] for v in g]
    for i,c in enumerate(cycles):
        for v,j in visits(g,c):terms[v].append((i,j))
    for v,ls in enumerate(terms):
        for t,q in enumerate(ORDERS):
            solver.Add(lower[v]+sum(weights[i]*costs(t,j) for i,j in ls)<=q)
    solver.Maximize(33*sum(weights)+sum(lower))
    assert solver.Solve()==solver.OPTIMAL
    for scale in (1,2,3,4,5,6,12,24,60,120,1000,10000,1000000):
        dual={"scale":scale,"weights":[(c,w) for c,var in zip(cycles,weights)
                if (w:=round(scale*var.solution_value()))>0]}
        bound=check(g,dual)
        if bound>369*scale:
            return dual,bound
    raise ValueError(solver.Objective().Value())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("indices",nargs="+",type=int)
    p.add_argument("--out",type=Path,default=Path(__file__).resolve().parent/"duals")
    a=p.parse_args()
    a.out.mkdir(exist_ok=True)
    classes=json.loads(Path(__file__).with_name("classes.json").read_bytes())["classes"]
    for i in a.indices:
        dual,b=solve(classes[i]["graph6"],10)
        print(i,"weights",len(dual["weights"]),"bound",b,"scale",dual["scale"],flush=True)
        (a.out/f"{i:03}.json").write_text(json.dumps(dual,separators=(",",":"))+"\n")
