"""Encode necessary switch-base windows as Boolean diagrams and generate/check binary LRAT."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT=Path(__file__).resolve().parent


def decode_graph6(record):
    bits=[(ord(c)-63)>>j&1 for c in record[1:] for j in range(5,-1,-1)]
    n=ord(record[0])-63
    g=[[] for _ in range(n)]
    for (j,i),b in zip(((j,i) for j in range(n) for i in range(j)),bits):
        if b:
            g[i].append(j)
            g[j].append(i)
    assert n==30 and all(len(ns)==3 for ns in g)
    return g


def graph_cycles(g, limit):
    for first in range(len(g)):
        def grow(path):
            neighbors=g[path[-1]]
            if len(path)>=3 and first in neighbors and path[1]<path[-1]:
                yield path
            if len(path)<limit:
                for v in neighbors:
                    if v>first and v not in path:
                        yield from grow(path+(v,))
        yield from grow((first,))


class Formula:
    def __init__(self):
        self.variables=1
        self.clauses=[(1,)]
        self.nodes={}
    def var(self):
        self.variables+=1
        return self.variables
    def add(self,*lits):
        if 1 not in lits:
            self.clauses.append(tuple(v for v in lits if v!=-1))
    def ite(self,decision,high,low):
        if high==low:
            return high
        if (high,low)==(1,-1): return decision
        if (high,low)==(-1,1): return -decision
        key=(decision,high,low)
        if key not in self.nodes:
            z=self.var()
            for d,v in ((-decision,high),(decision,low)):
                self.add(d,-z,v)
                self.add(d,z,-v)
            self.nodes[key]=z
        return self.nodes[key]
    def write(self,path):
        with path.open("w") as f:
            f.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            f.writelines(" ".join(map(str,row))+" 0\n" for row in self.clauses)


def encode(record,limit,cap,dual=None):
    g=decode_graph6(record)
    f=Formula()
    levels=[[f.var() for _ in range(3)] for _ in g]
    mark=[[f.var() for _ in range(3)] for _ in g]
    for (a,b,c),ms in zip(levels,mark):
        f.add(-b,a)
        f.add(-c,b)
        f.add(-b,*ms)
        for i,j in combinations(ms,2):
            f.add(-i,-j)
    # A term (v,-1) counts order. A term (v,j) counts minimum transit
    # omitting local edge j; marking that omitted edge increases the minimum.
    @lru_cache(maxsize=None)
    def at_least(terms,k):
        if k<=len(terms): return 1
        if k>sum(15 if j==-1 else 6 for _,j in terms): return -1
        (v,j),tail=terms[0],terms[1:]
        a,b,c=levels[v]
        def take(n):return at_least(tail,k-n)
        if j==-1:
            mid,large=take(7),take(15)
            small=take(3)
        else:
            mid=f.ite(mark[v][j],take(4),take(3))
            large=f.ite(mark[v][j],take(6),take(4))
            small=take(2)
        return f.ite(a,f.ite(b,f.ite(c,large,mid),small),take(1))
    if cap is not None:
        f.add(-at_least(tuple((v,-1) for v in range(len(g))),cap+1))
    for cycle in graph_cycles(g,limit):
        low=[]
        for i,v in enumerate(cycle):
            j,=set(g[v])-{cycle[i-1],cycle[(i+1)%len(cycle)]}
            low.append((v,g[v].index(j)))
        low=tuple(sorted(low))
        high=tuple((v,-1) for v,_ in low)
        for bad in (4,8,16,32):
            if bad>=len(cycle):
                f.add(at_least(low,bad+1),-at_least(high,bad))
    if dual is not None:
        from dual_bound import check
        assert cap is not None and check(g,dual)>cap*dual["scale"]
        # Every avoiding assignment has at least one cycle in this support
        # whose upper endpoint is below 32; otherwise all minima must exceed 32.
        f.add(*(-at_least(tuple((v,-1) for v in sorted(c)),32) for c,_ in dual["weights"]))
    at_least.cache_clear()
    return f


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cadical",type=Path,required=True)
    p.add_argument("--checker",type=Path,required=True)
    p.add_argument("--out",type=Path,default=ROOT/"certificates")
    p.add_argument("--limit",type=int,default=8)
    p.add_argument("--cap",type=int,default=None)
    p.add_argument("--duals",type=Path,help="directory of checked all-long bound witnesses")
    p.add_argument("--indices",type=int,nargs="+")
    p.add_argument("--workers",type=int,default=4)
    p.add_argument("--seconds",type=int,default=90)
    opts=p.parse_args()
    opts.out.mkdir(parents=True,exist_ok=True)
    entries=json.loads((ROOT/"classes.json").read_bytes())["classes"]
    def certify(i):
        stem=f"{i:03}-{opts.limit}-{opts.cap or 'unlimited'}"
        dual=json.loads((opts.duals/f"{i:03}.json").read_bytes()) if opts.duals else None
        if dual is not None: stem+="-dual"
        receipt=opts.out/(stem+".json")
        if receipt.exists():return
        with TemporaryDirectory() as directory:
            cnf,lrat=Path(directory)/"input.cnf",Path(directory)/"proof.lrat"
            formula=encode(entries[i]["graph6"],opts.limit,opts.cap,dual)
            formula.write(cnf)
            del formula
            started=time.monotonic()
            with (Path(directory)/"solver.log").open("w") as log:
                res=subprocess.run([opts.cadical,"--lrat","-t",str(opts.seconds),cnf,lrat],stdout=log)
            outcome={0:"timeout",10:"SAT",20:"UNSAT"}.get(res.returncode)
            if outcome is None:raise RuntimeError((res.returncode,stem))
            result=dict(index=i,base=entries[i]["graph6"],limit=opts.limit,cap=opts.cap,
                        seconds=round(time.monotonic()-started,2),outcome=outcome,
                        cnf_sha256=sha256(cnf.read_bytes()).hexdigest())
            if dual is not None:result["dual"]=dual
            if outcome=="UNSAT":
                out=subprocess.check_output([opts.checker,cnf,lrat],text=True).strip()
                packed=opts.out/(stem+".lrat.gz")
                with lrat.open("rb") as source, gzip.open(packed,"wb",compresslevel=3) as dst:
                    shutil.copyfileobj(source,dst)
                result.update(verified=out,proof_sha256=sha256(packed.read_bytes()).hexdigest())
            receipt.write_text(json.dumps(result,separators=(",",":"))+"\n")
            print(stem,outcome,result["seconds"],flush=True)
    indices=opts.indices if opts.indices is not None else [c["index"] for c in entries if c["original_rank"] is None]
    with ThreadPoolExecutor(opts.workers) as pool:list(pool.map(certify,indices))


if __name__=="__main__":main()
