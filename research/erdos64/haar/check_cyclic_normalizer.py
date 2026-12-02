from math import gcd

# A pair (i,j) denotes v^i u^j in the presentation with u^r=v^s.
def check(m, r, q, s, cycle, expected):
    def label(i, j):
        k, j = divmod(j, r)
        return (i+k*s) % m, j
    def shift(side, i, j):
        return [(1-side, *label(*p)) for p in [(i,j), (i,j+1), (i+pow(q,j,m),j)]]
    vertices = [(side, *label(i,j)) for side,i,j in cycle]
    assert len(set(vertices)) == len(vertices) == expected
    for first, second in zip(vertices, vertices[1:] + vertices[:1]):
        if first[0]:
            first, second = second, first
        assert second in shift(*first), (m,r,q,s,first,second)

counts = {}
for m in range(3,51):
    for q in range(2,m):
        if gcd(q,m) != 1:
            continue
        for r in range(2,25):
            if pow(q,r,m) != 1:
                continue
            for s in range(m):
                if (q-1)*s%m:
                    continue
                def lower(side,i): return (side,i,0)
                def upper(side,i): return (side,i,1)
                L, H = lower, upper
                if q == 2:
                    c = [L(0,0),H(1,0),H(0,0),H(1,2),L(0,2),L(1,2),L(0,1),L(1,1)]
                    case = 'doubling'
                elif q == m-2:
                    c = [L(0,0),H(1,0),H(0,0),H(1,-2),L(0,-2),L(1,-1),L(0,-1),L(1,0)]
                    case = 'negative doubling'
                elif q == m-1 and r == 2:
                    n = 2 if s == 0 else 4
                    c = [(side,0,j+side) for j in range(n) for side in (0,1)]
                    case = 'inversion, two rails'
                elif q == m-1:
                    c = [(0,0,0),(1,1,0),(0,1,0),(1,2,0),(0,2,0),(1,2,1),(0,2,1),(1,2,2),
                         (0,2,2),(1,2,3),(0,2,3),(1,1,3),(0,1,2),(1,1,2),(0,1,1),(1,0,1)]
                    case = 'inversion, four rails'
                else:
                    c = [L(0,0),L(1,1),L(0,1),L(1,2),L(0,2),H(1,2),H(0,2),H(1,2+q),
                         L(0,2+q),L(1,2+q),L(0,1+q),L(1,1+q),L(0,q),H(1,q),H(0,0),H(1,0)]
                    case = 'other multipliers'
                expected = {
                    'doubling': 8,
                    'negative doubling': 8,
                    'inversion, two rails': 4 if s == 0 else 8,
                    'inversion, four rails': 16,
                    'other multipliers': 16,
                }[case]
                check(m, r, q, s, c, expected)
                counts[case] = counts.get(case,0)+1
for case, total in counts.items():
    print(f'{case}: {total} presentations checked')
print('total:', sum(counts.values()))
