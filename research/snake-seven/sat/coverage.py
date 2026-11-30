"""Independent orbit expansion of the 381 saved representatives, without paired.canonical."""
import itertools, json, pathlib, hashlib, collections
from pathlib import Path
here=Path(__file__).parent
pairs=[]
for line in (here/'paired7.tsv').read_text().splitlines():
    ix,p,q=line.split()
    assert int(ix)==len(pairs)
    pairs.append((tuple(map(int,p.split(','))),tuple(map(int,q.split(',')))))
assert len(pairs)==381
def wt(n):return bin(n).count('1')
def flips(p):return tuple((a^b).bit_length()-1 for a,b in zip(p,p[1:]))
def permute(v,sigma):return sum((v>>i&1)<<j for i,j in enumerate(sigma))
start=(0,1,3,7)
witness={}
for ix,(p,q) in enumerate(pairs):
    for rev,(first,other) in enumerate(((p,q),(q,p))):
        axes=flips(first)
        assert len(set(axes))==3
        free=[i for i in range(7) if i not in axes]
        for tail in itertools.permutations(range(3,7)):
            sigma=[None]*7
            for i,tgt in zip(axes+tuple(free),(0,1,2)+tail):sigma[i]=tgt
            def act(v):return permute(v^first[0],sigma)
            assert tuple(map(act,first))==start
            raw=tuple(map(act,other))
            assert len(set(p+q))==8 and len(set(start+raw))==8
            old=witness.setdefault(raw,(ix,rev,sigma))
            assert old[0]==ix,('different orbit rep',old[0],ix)
all_raw=set()
for e in range(128):
    if wt(e)%2!=1:continue
    for b,j,k in itertools.permutations(range(7),3):
        q1=e^(1<<b);q2=q1^(1<<j);q3=q2^(1<<k)
        q=(e,q1,q2,q3)
        if all(wt(y^x)>1 for x in start for y in q):all_raw.add(q)
assert witness.keys()==all_raw
histogram=collections.Counter(wt(q[0]) for q in all_raw)
orbit_sizes=collections.Counter(ix for ix,rev,sigma in witness.values())
assert set(orbit_sizes)==set(range(381))
result=here/'coverage-certificate.json'
result.write_text(json.dumps([[list(k),*witness[k]] for k in sorted(witness)],separators=(',',':'))+'\n')
print('representatives',len(pairs),'labeled valid end-pieces',len(witness),
      'endpoint Hamming distances',sorted(histogram.items()),'orbit sizes',sorted(collections.Counter(orbit_sizes.values()).items()),
      'witness bytes',result.stat().st_size,'sha256',hashlib.sha256(result.read_bytes()).hexdigest())
