"""Double-ended cube symmetry via translation, coordinate permutation and reversal."""
import itertools,argparse
from pathlib import Path
from prefixes import prefixes

def flips(path):return tuple((x^y).bit_length()-1 for x,y in zip(path,path[1:]))
def canonical(d,p,q):
    a=flips(p);b=flips(q);delta=p[0]^q[0]
    # Among coordinates seen by the start, first-appearance order fixes the relabeling.
    fixed=list(dict.fromkeys(a))
    # Remaining coordinates with endpoint-difference 1 get smaller indices, then
    # first use in the reversed suffix breaks ties within each of the two classes.
    tail=list(dict.fromkeys(b+tuple(range(d))))
    fixed.extend(sorted((j for j in tail if j not in fixed),key=lambda j:-((delta>>j)&1)))
    ren={v:i for i,v in enumerate(fixed)}
    return tuple(ren[v] for v in a),sum(((delta>>v)&1)<<i for i,v in enumerate(fixed)),tuple(ren[v] for v in b)
def decode(key):
    a,e,b=key
    p=[0];q=[e]
    for v in a:p.append(p[-1]^(1<<v))
    for v in b:q.append(q[-1]^(1<<v))
    return p,q

def paired(d,edges,depth):
    def pop(x):return bin(x).count('1')
    found=set()
    for p in prefixes(d,depth):
        forbidden={w for v in p for w in [v]+[v^(1<<a) for a in range(d)]}
        def suffix(q):
            if len(q)==depth+1:
                forward=canonical(d,p,q);back=canonical(d,q,p)
                found.add(min(forward,back));return
            for j in range(d):
                x=q[-1]^(1<<j)
                if x not in forbidden and x not in q and all(pop(x^v)!=1 for v in q[:-1]):suffix(q+[x])
        for e in range(1<<d):
            if pop(e)%2==edges%2 and e not in forbidden:suffix([e])
    for key in sorted(found):yield decode(key)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('d',type=int);parser.add_argument('edges',type=int);parser.add_argument('depth',type=int);a=parser.parse_args()
    for i,(p,q) in enumerate(paired(a.d,a.edges,a.depth)):
        print(i,','.join(map(str,p)),','.join(map(str,q)))
