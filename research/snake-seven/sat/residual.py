"""Selection plus directed modular rank, specialized to a fixed first-use prefix."""
from pathlib import Path
from functools import lru_cache
import argparse,itertools
from encode import Formula

def wt(x):return bin(x).count('1')

@lru_cache(None)
def forest(m,d=4):
    for v in range(1<<d):
        if m>>v&1:
            adj=[v^(1<<j) for j in range(d) if m>>(v^(1<<j))&1]
            if len(adj)>2:
                return max(forest(m^(1<<w),d) for w in [v]+adj[:3])
    core=m
    while core:
        for v in range(1<<d):
            if core>>v&1 and sum(core>>(v^(1<<j))&1 for j in range(d))<=1:
                core ^= 1<<v;break
        else:
            return max(forest(m^(1<<w),d) for w in range(1<<d) if core>>w&1)
    return wt(m)

def build(d,edges,path,prefix,faces,endprefix=()):
    n=1<<d; count=edges+2-len(prefix)-max(len(endprefix)-1,0);root=prefix[-1]
    tail=endprefix[-1] if endprefix else None
    allneighbors=[[v^(1<<a) for a in range(d)] for v in range(n)]
    assert all(w in allneighbors[v] for v,w in zip(prefix,prefix[1:]))
    assert len(set(prefix))==len(prefix)
    assert all(w not in allneighbors[v] for i,v in enumerate(prefix) for w in prefix[i+2:])
    banned=set(prefix[:-1])
    for v in prefix[:-1]:banned.update(allneighbors[v])
    banned.discard(root)
    if endprefix:
        assert all(w in allneighbors[v] for v,w in zip(endprefix,endprefix[1:]))
        assert len(set(endprefix))==len(endprefix) and not set(prefix)&set(endprefix)
        assert all(w not in allneighbors[v] for i,v in enumerate(endprefix) for w in endprefix[i+2:])
        assert all(w not in allneighbors[v] for v in prefix for w in endprefix)
        other=set(endprefix[:-1])
        for v in endprefix[:-1]:other.update(allneighbors[v])
        other.discard(tail);banned.update(other)
    reach={root};stack=[root]
    while stack:
        v=stack.pop()
        for w in allneighbors[v]:
            if w not in banned and w not in reach:reach.add(w);stack.append(w)
    V=sorted(reach);near={v:[w for w in allneighbors[v] if w in reach] for v in V}
    f=Formula();S={v:f.var() for v in V}
    f.add(S[root]);parity=lambda v:wt(v^root)%2
    if endprefix:
        if tail not in reach or parity(tail)!=(count-1)%2:f.add();f.write(path);return f,V
        f.add(S[tail])
    for k in (0,1):
        s=[S[v] for v in V if parity(v)==k]
        target=(count+1-k)//2
        if len(s)<target:f.add();f.write(path);return f,V
        f.exactly(s,target)
    arcs={(v,w):f.var() for v in V for w in near[v]}
    bits=(count//2).bit_length()
    ranks={v:[f.var() for _ in range(bits)] for v in V}
    for a in ranks[root]:f.add(-a)
    for v in V:
        inc=[arcs[w,v] for w in near[v]];out=[arcs[v,w] for w in near[v]]
        f.amo(inc);f.amo(out)
        if v==root:
            for z in inc:f.add(-z)
        else:f.add(-S[v],*inc)
        if tail is not None:
            if v==tail:
                for z in out:f.add(-z)
            else:f.add(-S[v],*out)
        for a,b,c in itertools.combinations(near[v],3):f.add(-S[v],-S[a],-S[b],-S[c])
        carries=list(ranks[v][:1])
        if parity(v):
            for i in range(1,bits-1):
                y=f.var();a=carries[-1];b=ranks[v][i];f.add(-y,a);f.add(-y,b);f.add(-a,-b,y);carries.append(y)
        for w in near[v]:
            a=arcs[v,w];f.add(-a,S[v]);f.add(-a,S[w])
            if w>v:
                b=arcs[w,v];f.add(-S[v],-S[w],a,b);f.add(-a,-b)
            if parity(v):
                f.same(a,-ranks[v][0],ranks[w][0])
                for i in range(1,bits):f.xor(ranks[w][i],ranks[v][i],carries[i-1],a)
            else:
                for j,k in zip(ranks[v],ranks[w]):f.same(a,j,k)
    for ax in itertools.combinations(range(d),2):
        a,b=[1<<j for j in ax]
        for v in V:
            square=[v,v^a,v^b,v^a^b]
            if not v&(a|b) and all(w in reach for w in square):f.add(*[-S[w] for w in square])
    if faces:
        for axes in itertools.combinations(range(d),4):
            mask=sum(1<<i for i in axes)
            blocks=[];caps=[]
            for base in range(n):
                if base&mask:continue
                face=[base+sum(1<<a for j,a in enumerate(axes) if i>>j&1) for i in range(16)]
                m=sum(1<<i for i,v in enumerate(face) if v in reach)
                caps.append(forest(m));blocks.append([S[v] for v in face if v in reach])
            if sum(caps)<count:
                f.add();break
            if sum(caps)>count+faces:continue
            thresh=[]
            for xs,k in zip(blocks,caps):
                if not xs:continue
                c=f.threshold(xs,k+1)
                if k<len(c):f.add(-c[k])
                thresh.extend(c[:k])
            f.exactly(thresh,count)
    f.write(path);return f,V
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('dim',type=int);p.add_argument('edges',type=int);p.add_argument('file',type=Path);p.add_argument('--prefix',default='0,1,3,7');p.add_argument('--faces',type=int,default=0);p.add_argument('--suffix',default='');a=p.parse_args()
    f,V=build(a.dim,a.edges,a.file,list(map(int,a.prefix.split(','))),a.faces,list(map(int,a.suffix.split(','))) if a.suffix else []);print('residual vertices',len(V),'CNF',f.last,len(f.clauses))
