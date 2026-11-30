"""Check the 22- and 23-orbit exclusions without a solver."""
from collections import Counter
from functools import reduce
from itertools import groupby
from math import gcd
from pathlib import Path
import json
import lzma

from affine_graph import VERTICES, graph6, multiply, omitted_ports, short_cycles

ROOT = Path(__file__).resolve().parent


def orbit(v):
    a, b = v
    return 3*(b*pow(a, -1, 31)%31) + (1, 5, 25).index(pow(a, 10, 31))


def families():
    for word in short_cycles():
        if len(word) > 15:
            continue
        path = omitted_ports(word)
        inc = Counter(tuple(sorted(3*orbit(multiply(h, v))+p for v, p in path)) for h in VERTICES)
        assert all(w % 10 == 0 for w in inc.values())
        yield len(word), [(row, inc[row]//10) for row in sorted(inc)]


def inequalities(n):
    result = []
    for length, translated in families():
        group = []
        for row, weight in translated:
            coeff = Counter(row)
            divisor = reduce(gcd, coeff.values())
            lower = ((33-2*length+divisor-1)//divisor)*divisor
            group.append((lower, coeff, weight))
        if length == 14:
            residual = 93-4*n-sum(w*(lower-5) for lower, _, w in group)
            if residual < 0:
                return None
        for lower, coeff, weight in group:
            result.append((lower, coeff))
            if length == 14:
                result.append((-lower-residual//weight, {k:-v for k,v in coeff.items()}))
    result.append((n,{3*j+2:1 for j in range(93)}))
    result.append((-n,{3*j+2:-1 for j in range(93)}))
    return [(rhs, [(j, tuple(c.get(3*j+p, 0) for p in range(3)))
                   for j in sorted({i//3 for i in c})]) for rhs, c in result]


def check_leaf(terms, rows, fixed):
    score = [0]*279
    required = 0
    for term in terms:
        idx, weight = (term, 1) if isinstance(term, int) else term
        assert type(idx) is int and 0 <= idx < len(rows)
        assert type(weight) is int and weight > 0
        rhs, parts = rows[idx]
        diffs = []
        d = 0
        for j, co in parts:
            if fixed[j] >= 0:
                rhs -= co[fixed[j]]
            else:
                a = min(co)
                rhs -= a
                v = (co[0]-a,co[1]-a,co[2]-a)
                d = gcd(d, gcd(v[0], gcd(v[1],v[2])))
                diffs.append((3*j, v))
        d = max(1,d)
        required += weight*((rhs+d-1)//d)
        for start, v in diffs:
            for p in range(3):
                score[start+p] += weight*(v[p]//d)
    assert sum(max(score[j:j+3]) for j in range(0,279,3)) < required


def verify(tree, rows, fixed):
    if tree[0] == 'L':
        check_leaf(tree[1:],rows,fixed)
        return 0,1
    j = tree[0]
    assert type(j) is int and 0 <= j < 93 and fixed[j] < 0 and len(tree) == 4
    branches,leaves = 1,0
    for p, child in enumerate(tree[1:]):
        fixed[j] = p
        b,l = verify(child,rows,fixed)
        branches += b
        leaves += l
    fixed[j] = -1
    return branches,leaves


def main():
    assert graph6() == (ROOT/'agl_31_g14.g6').read_bytes()
    assert inequalities(23) is None
    print('23 marked orbits: orbit sum contradicts the three rounded even rows.',flush=True)
    rows = inequalities(22)
    tree = json.loads(lzma.decompress((ROOT/'22.json.xz').read_bytes()))
    b,l = verify(tree,rows,[-1]*93)
    print('22 marked orbits:',b,'ternary branches,',l,'integer contradictions.',flush=True)


if __name__ == '__main__':
    main()
