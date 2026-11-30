"""Compress forbidden-neighbor witnesses as oriented chords of a numbered path."""
from collections import Counter
from itertools import combinations, islice
from pathlib import Path
import sys

from path_trace_fast import rotations
from path_rotations import vertices


def route_to_endpoint(adj, index):
    n=len(adj)
    ordered=tuple(range(n))
    queue=[(ordered,())]
    seen={ordered}
    ends=set()
    for step,(p,moves) in enumerate(queue):
        if step==100: break
        for rev,q in enumerate((p,p[::-1])):
            u=q[0]
            if u not in ends:
                if len(ends)==index:
                    number=0
                    for digit in reversed(moves):
                        number=number*(2*n+1)+digit
                    return u,2*number+rev
                ends.add(u)
        for rev,q in enumerate((p,p[::-1])):
            for j in range(2,n):
                if adj[q[0]] >> q[j] & 1:
                    child=q[j-1::-1]+q[j:]
                    if child[0]>child[-1]: child=child[::-1]
                    if child not in seen:
                        seen.add(child)
                        queue.append((child,moves+(1+j+n*rev,)))
    raise ValueError(('missing endpoint',index))


def witness_rows(adj, u):
    rows = {}
    def dfs(v, used, depth, chords):
        if depth in (3,7,15):
            rows[chords] = rows.get(chords,0) | (1 << v)
        if depth < 15:
            for w in vertices(adj[v] & ~used):
                extra = () if abs(v-w) == 1 else ((v,w),)
                dfs(w,used | (1 << w),depth+1,chords+extra)
    dfs(u,1 << u,0,())
    return rows


def cover(rows, possible, cheap):
    cheap_hits = 0
    for code,bits in rows.items():
        if len(code) <= cheap:
            cheap_hits |= bits
    all_hits = 0
    for hits in rows.values():
        all_hits |= hits
    remaining = all_hits & possible & ~cheap_hits
    selected = []
    while remaining:
        code = max((c for c,bits in rows.items() if bits & remaining),
                   key=lambda c:(bin(rows[c] & remaining).count('1')/(len(c)+1),-len(c),c))
        remaining &= ~rows[code]
        selected.append(code)
    return all_hits & possible,selected


def visit_order(n, hints, cheap=1):
    state=0
    stats=Counter()
    payload=[]
    routes=[]
    groups_data=[]
    allv=(1 << n)-1
    def run(adj):
        nonlocal state
        hint=hints[state]-65
        state+=1
        u,rotation=route_to_endpoint(adj,hint)
        possible = allv & ~(adj[u] | 1<<u)
        rows = witness_rows(adj,u)
        deny,codes=cover(rows,possible,cheap)
        chords=sorted((a,b) for a in range(n) for b in vertices(adj[a]) if abs(a-b)>1)
        # Highest bit first is the order used by the Lean row decoder.
        chords.reverse()
        labels={ch:i for i,ch in enumerate(chords)}
        # Each oriented list is encoded in base d+1 with a stop digit.
        # The stream gives its length, followed by that many chord indices.
        width=max(1,(len(chords)-1).bit_length())
        stats['programs']+=len(codes)
        stats['bits']+=5+len(codes)*3+width*sum(map(len,codes))
        stats['states']+=1
        stats['denied']+=bin(deny).count('1')
        radix=max(2,len(chords)+1)
        digits=[]
        for code in codes:
            if digits:
                digits.append(0)
            digits.extend(labels[c]+1 for c in code)
        program=0
        for digit in reversed(digits):
            program=program*radix+digit
        payload.append(32*program+hint)
        routes.extend((rotation,program))
        need=(2 if u==0 else 3)-bin(adj[u]).count('1')
        assert need>0
        for candidates in reversed(list(combinations(vertices(possible & ~deny),need))):
            next_adj=list(adj)
            feasible=True
            for i,w in enumerate(candidates):
                if i:
                    second=witness_rows(next_adj,u)
                    reason=min((code for code,hits in second.items() if hits >> w & 1),
                               key=len,default=None)
                    if reason is not None:
                        feasible=False
                        break
                next_adj[u]|=1 << w
                next_adj[w]|=1 << u
            if len(candidates)>1:
                groups_data.append(feasible)
            if feasible:
                run(tuple(next_adj))
    run(tuple(((1<<i)>>1) | ((2<<i)&allv) for i in range(n)))
    assert state==len(hints)
    return stats,payload,groups_data,routes


if __name__=='__main__':
    folder=Path(sys.argv[1])
    cheap=int(sys.argv[2])
    for n in map(int,sys.argv[3:]):
        stats,tokens,groups,routes=visit_order(n,(folder/f'n{n}.txt').read_bytes(),cheap)
        out=folder/f'chords{cheap}'
        out.mkdir(exist_ok=True)
        (out/f'n{n}.tokens').write_text(','.join(map(str,tokens)))
        (out/f'n{n}.routes').write_text(','.join(map(str,routes)))
        flags=[not good for good in groups]
        chunks=[(len(flags[j:j+128]),sum(int(b)<<i for i,b in enumerate(flags[j:j+128])))
                for j in range(0,len(flags),128)]
        (out/f'n{n}.flags').write_text(','.join(f'({k},{v})' for k,v in chunks))
        print(n,dict(stats),'pair flags',len(groups),'literal bytes',
              (out/f'n{n}.tokens').stat().st_size,flush=True)
