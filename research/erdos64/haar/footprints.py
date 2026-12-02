"""Find local commutation hypotheses sufficient for a dyadic cycle."""
from itertools import combinations
from collections import Counter
from patch import Patch

def footprint(cells):
    horizontals=set()
    verticals=set()
    for x,y in cells:
        horizontals.update(((x,y),(x,y+1)))
        verticals.update(((x,y),(x+1,y)))
    points=sorted(horizontals|verticals|{(x+1,y) for x,y in horizontals}|{(x,y+1) for x,y in verticals})
    p=Patch(1,1)
    p.size=len(points)
    p.steps=[(points.index((x,y)),points.index((x+1,y))) for x,y in sorted(horizontals)],[(points.index((x,y)),points.index((x,y+1))) for x,y in sorted(verticals)]
    p.deltas=[(i,j) for s in p.steps for i,j in s]
    for a,b in p.steps[0]:
        for c,d in p.steps[1]:
            if a==c:
                p.deltas.append((b,d))
    return p

if __name__=='__main__':
    for n in range(1,7):
        hits=[]
        for cells in combinations([(x,y) for x in range(3) for y in range(3)],n):
            if min(x for x,y in cells)>0 or min(y for x,y in cells)>0: continue
            p=footprint(cells)
            nodes,unsolved=p.certify()
            if not unsolved:
                counts=Counter(len(a.get('cycle',())) for a in nodes.values())
                hits.append((len(nodes),cells,counts))
        print(n,len(hits), sorted(hits,key=lambda h:h[0])[:2],flush=True)
        if hits: break
