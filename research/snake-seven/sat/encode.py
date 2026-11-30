"""Generate a selected-vertex, oriented-edge SAT encoding of an induced cube path."""
import argparse
import itertools
from pathlib import Path
import json

class Formula:
    def __init__(self):
        self.last = 0
        self.clauses = []
    def var(self):
        self.last += 1
        return self.last
    def add(self, *clause):
        self.clauses.append(tuple(clause))
    def amo(self, xs):
        for a,b in itertools.combinations(xs,2):
            self.add(-a,-b)
    def threshold(self, xs, cap):
        if len(xs)==1: return xs
        m=len(xs)//2
        a=self.threshold(xs[:m],cap); b=self.threshold(xs[m:],cap)
        r=[self.var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(r):
                    self.add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),r[k-1])
                if k<len(r):
                    self.add(*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []),-r[k])
        return r
    def exactly(self, xs, n):
        s=self.threshold(xs,n+1)
        if n:self.add(s[n-1])
        if n<len(s):self.add(-s[n])
    def same(self, guard, a, b):
        self.add(-guard,-a,b)
        self.add(-guard,a,-b)
    def xor(self, y, a, b, guard):
        self.add(-guard,-a,-b,-y); self.add(-guard,a,b,-y)
        self.add(-guard,a,-b,y); self.add(-guard,-a,b,y)
    def write(self,file):
        with file.open('w') as out:
            print('p cnf',self.last,len(self.clauses),file=out)
            for c in self.clauses: print(*c,0,file=out)

def generate(args):
    dim=args.dim; verts=1<<dim; count=args.edges+1
    f=Formula()
    s=[f.var() for v in range(verts)]
    adjacent=[[v^(1<<i) for i in range(dim)] for v in range(verts)]
    parity=[v.bit_count()%2 if hasattr(int,'bit_count') else bin(v).count('1')%2 for v in range(verts)]
    prefix=[0,1,3,7] if args.prefix is None else list(map(int,args.prefix.split(',')))
    for v in prefix: f.add(s[v])
    for parityvalue in range(2):
        f.exactly([s[v] for v in range(verts) if parity[v]==parityvalue], (count+1-parityvalue)//2)
    directed={(v,w):f.var() for v in range(verts) for w in adjacent[v]}
    for v in range(verts):
        enter=[directed[w,v] for w in adjacent[v]]
        leave=[directed[v,w] for w in adjacent[v]]
        f.amo(enter);f.amo(leave)
        if v==0:
            for z in enter:f.add(-z)
        else:f.add(-s[v],*enter)
        for w in adjacent[v]:
            o=directed[v,w]
            f.add(-o,s[v]);f.add(-o,s[w])
            if w<v:continue
            f.add(-s[v],-s[w],o,directed[w,v])
            f.add(-o,-directed[w,v])
        if args.degree:
            for a,b,c in itertools.combinations(adjacent[v],3):
                f.add(-s[v],-s[a],-s[b],-s[c])
    for v,w in zip(prefix,prefix[1:]):f.add(directed[v,w])
    if args.rank=='binary':
        bits=(count//2).bit_length()
        half=[[f.var() for _ in range(bits)] for v in range(verts)]
        for z in half[0]:f.add(-z)
        for v in range(verts):
            carries=[None,None]
            if parity[v]:
                if bits>=2:carries[1]=half[v][0]
                for i in range(2,bits):
                    c=f.var();f.add(-c,carries[i-1]);f.add(-c,half[v][i-1])
                    f.add(-carries[i-1],-half[v][i-1],c);carries.append(c)
            for w in adjacent[v]:
                g=directed[v,w]
                if not parity[v]:
                    for a,b in zip(half[v],half[w]):f.same(g,a,b)
                else:
                    f.same(g,-half[v][0],half[w][0])
                    for i in range(1,bits):f.xor(half[w][i],half[v][i],carries[i],g)
    if args.faces:
        for axes in itertools.combinations(range(dim),2):
            a,b=(1<<i for i in axes)
            for v in range(verts):
                if v&(a|b)==0:f.add(-s[v],-s[v^a],-s[v^b],-s[v^a^b])
    f.write(args.file)
    return f
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('dim',type=int);p.add_argument('edges',type=int);p.add_argument('file',type=Path)
    p.add_argument('--prefix');p.add_argument('--rank',choices=['binary','none'],default='binary')
    p.add_argument('--no-degree',dest='degree',action='store_false')
    p.add_argument('--no-faces',dest='faces',action='store_false')
    f=generate(p.parse_args());print(f.last,len(f.clauses))
