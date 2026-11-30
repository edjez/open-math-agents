"""Verify affine fixtures for all integer parameter values t >= 2 using linear inequalities."""
from pathlib import Path
import json
p=Path(__file__).parent
def nonnegative(a,b):return a>=0 and 2*a+b>=0
for fam in json.loads((p/'affine-families.json').read_text()):
    W,d=fam['squareSide'],fam['sideOffset'];tiles=fam['cells'];keys=set();A=B=C=0
    for size,x,y,u,v,dx,dy in tiles:
        assert size>0 and abs(dx-dy)==1 and min(dx,dy) in [-1,0]
        assert (size,min(dx,dy)) not in keys;keys.add((size,min(dx,dy)))
        assert nonnegative(x,u) and nonnegative(y,v)
        assert nonnegative(W-x-size,d-u-dx) and nonnegative(W-y-size,d-v-dy)
        A+=size*size;B+=size*(dx+dy);C+=dx*dy
    assert (A,B,C)==(W*W,2*W*d,d*d)
    for j,(k,x,y,u,v,dx,dy) in enumerate(tiles):
        for l,X,Y,U,V,DX,DY in tiles[:j]:
            assert any([nonnegative(X-x-k,U-u-dx),nonnegative(x-X-l,u-U-DX),
                        nonnegative(Y-y-k,V-v-dy),nonnegative(y-Y-l,v-V-DY)])
    print(len(tiles),'tiles, square side',W,'* t +',d,'all t >= 2 verified')
