"""Find a certificate for a dyadic cycle using only a rectangular labelled patch."""
from itertools import combinations
from collections import Counter
import sys

class Patch:
    def __init__(self, w, h):
        self.w,self.h=w,h
        self.size=w*h
        self.steps=[(i,i+1) for i in range(w*h) if i%w+1<w],[(i,i+w) for i in range(w*h-w)]
        self.deltas=[(i,j) for steps in self.steps for i,j in steps]
        self.deltas.extend((i+1,i+w) for i in range(w*h-w) if i%w+1<w)

    def join(self, partition, i, j):
        p=list(partition)
        def get(a):
            while p[a]!=a:
                p[a]=p[p[a]]
                a=p[a]
            return a
        def merge(a,b):
            a,b=get(a),get(b)
            if a==b: return False
            if a>b: a,b=b,a
            p[b]=a
            return True
        merge(i,j)
        while True:
            changed=False
            for steps in self.steps:
                f,inv={},{}
                for a,b in steps:
                    k,r=get(a),get(b)
                    if k in f: changed|=merge(b,f[k])
                    else: f[k]=b
                    if r in inv: changed|=merge(a,inv[r])
                    else: inv[r]=a
            if not changed: break
        return tuple(get(a) for a in range(self.size))

    def cycle(self,part):
        n=self.size
        # Triples are (left cell, right cell, shift id/u/v).
        moves=[(i,i,0) for i in range(n)]+[(i,j,k) for k,steps in enumerate(self.steps,1) for i,j in steps]
        adj={}
        for i,j,t in moves:
            a,b=part[i],n+part[j]
            adj.setdefault(a,{})[b]=(i,j,t)
            adj.setdefault(b,{})[a]=(i,j,t)
        for length in (4,8,16,32):
            if length>len(adj): continue
            for o in sorted(adj):
                if o>=n: break
                path=[o]
                seen={o}
                def dfs():
                    v=path[-1]
                    if len(path)==length:
                        return path.copy() if o in adj[v] else None
                    for u in adj[v]:
                        if u in seen or u<o: continue
                        seen.add(u);path.append(u)
                        got=dfs()
                        if got: return got
                        path.pop();seen.remove(u)
                    return None
                c=dfs()
                if c:
                    return c,[adj[a][b] for a,b in zip(c,c[1:]+c[:1])]
        return None,None

    def certify(self):
        n=self.size
        nodes={};unsolved=[]
        def walk(p):
            if p in nodes:return
            nodes[p]={}
            for i,j in self.deltas:
                if p[i]==p[j]:
                    nodes[p]['bad']=(i,j)
                    return
            cycle,edges=self.cycle(p)
            if not cycle:
                unsolved.append(p)
                return
            nodes[p]['cycle']=cycle
            nodes[p]['edges']=edges
            children={}
            for a,b in combinations(cycle,2):
                if a//n!=b//n: continue
                i,j=a%n,b%n
                child=self.join(p,i,j)
                children[i,j]=child
                walk(child)
            nodes[p]['children']=children
        walk(tuple(range(n)))
        return nodes,unsolved

if __name__=='__main__':
    for wh in sys.argv[1:] or ('4x3','4x4','5x4'):
        w,h=map(int,wh.split('x'))
        nodes,unsolved=Patch(w,h).certify()
        print(wh, len(nodes),len(unsolved),Counter(len(n.get('cycle',())) for n in nodes.values()),flush=True)
