"""Independent finite checks for the square-factor and K2,3 arguments. Python 3.10+."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

# Vertex sets, internal edges, and incident ports from the explicit five-cell templates.
CELLS = [
    (1, [], (0, 0, 0)),
    (3, [(0,1),(0,2),(1,2)], (0,1,2)),
    (7, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)], (3,4,5)),
    (7, [(0,1),(0,2),(1,2),(1,3),(2,4),(3,6),(4,5),(4,6),(5,6)], (0,3,5)),
    (15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(4,7),(5,8),
          (6,7),(7,10),(8,11),(8,12),(9,11),(9,13),(10,13),(10,14),(11,12),
          (12,14),(13,14)], (3,5,9)),
]
FORBIDDEN = {4, 8, 16, 32}


def path_lengths(size, edges, start, stop):
    adj = [set() for _ in range(size)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    def visit(x, seen):
        if x == stop:
            yield len(seen)
        else:
            for y in adj[x] - seen:
                yield from visit(y, seen | {y})
    return set(visit(start, {start}))


def oriented_profiles():
    profiles = set()
    for kind, (size, edges, ports) in enumerate(CELLS):
        for assignment in permutations(ports):
            low = []
            for skipped in range(3):
                a, b = [assignment[i] for i in range(3) if i != skipped]
                lengths = path_lengths(size, edges, a, b)
                assert lengths == set(range(min(lengths), size + 1))
                low.append(min(lengths))
            profiles.add((kind, tuple(low)))
    return sorted(profiles)


def cycles_on_assignment(assignment, tests):
    """Tests list (vertex, unused incident slot), one list per relevant base cycle."""
    for cycle in tests:
        low = sum(assignment[v][1][slot] for v, slot in cycle)
        high = sum(CELLS[assignment[v][0]][0] for v, _ in cycle)
        if any(low <= k <= high for k in FORBIDDEN):
            return False
    return True


def encode_cycle(neighbors, cycle):
    result = []
    for i, x in enumerate(cycle):
        used = (cycle[i-1], cycle[(i+1) % len(cycle)])
        skipped, = [slot for slot, y in enumerate(neighbors[x]) if y not in used]
        result.append((x, skipped))
    return result


def check_contraction(profiles):
    # -1 denotes the third, exterior edge at a degree-two vertex.
    k23 = [(2,3,4), (2,3,4), (0,1,-1), (0,1,-1), (0,1,-1)]
    tests = [encode_cycle(k23, (0,i,1,j)) for i,j in combinations((2,3,4),2)]
    patterns = {tuple(s[0] for s in a) for a in product(profiles, repeat=5)
                if cycles_on_assignment(a, tests)}
    assert patterns == {(1,0,0,0,0), (0,1,0,0,0)}
    # Any extra tip-tip edge closes a base triangle through the triangle branch.
    # Any shared exterior neighbor gives two base squares, each through two tips.
    singleton, = [s for s in profiles if s[0] == 0]
    triangle, = [s for s in profiles if s[0] == 1]
    # Each exterior orientation is tried; slot 2 at the exterior vertex is
    # its edge leading away from the two common tips.
    for outside in profiles:
        for first, second in permutations((triangle, singleton)):
            a = [first, second, singleton, singleton, outside]
            tests = [[(branch,2),(2,0),(3,0),(4,2)] for branch in (0,1)]
            assert not cycles_on_assignment(a, tests)
    assert not cycles_on_assignment([triangle,singleton,singleton],[[(0,0),(1,0),(2,0)]])
    # Try every correspondence between the triangle vertices and the labelled tips.
    symmetric_edges = {frozenset(edge) for edge in CELLS[2][1]}
    for perm in permutations(range(3)):
        physical = {(0,1),(0,2),(1,2)} | {(perm[i],3+i) for i in range(3)} | {(3+i,6) for i in range(3)}
        for boundary in permutations(range(3)):
            # Map template index i to the triangle and tip of boundary[i].
            image = [perm[i] for i in boundary] + [3+i for i in boundary] + [6]
            assert {frozenset(image[v] for v in e) for e in symmetric_edges} == {
                frozenset(e) for e in physical}
            assert [image[i] for i in CELLS[2][2]] == [3+i for i in boundary]
    print('K2,3: two labelled kind patterns; shared exterior neighbor excluded; 36 port identifications.')


def square_cases(profiles):
    # Corner slots 0,1,2 point to the preceding corner, next corner, and exterior.
    cases = []
    for a in product(profiles, repeat=4):
        if cycles_on_assignment(a, [[(v,2) for v in range(4)]]):
            cases.append(a)
    counts = Counter(sum(CELLS[s[0]][0] for s in a) for a in cases)
    assert counts == {6:4, 14:12}
    # A chord adds two triangles to the square (a diamond).
    diamond = [(1,2,3), (0,2,-1), (0,1,3), (0,2,-1)]
    cycles = [(0,1,2), (0,2,3), (0,1,2,3)]
    tests = [encode_cycle(diamond, cycle) for cycle in cycles]
    assert not any(cycles_on_assignment(a, tests) for a in product(profiles, repeat=4))
    return cases


def transit(a, distance):
    lengths = set()
    for direction in (1,-1):
        walk = [0]
        while walk[-1] != distance:
            walk.append((walk[-1]+direction) % 4)
        unused = [0 if direction==1 else 1] + [2]*(len(walk)-2) + [1 if direction==1 else 0]
        minimum = sum(a[v][1][s] for v,s in zip(walk, unused))
        maximum = sum(CELLS[a[v][0]][0] for v in walk)
        lengths.update(range(minimum,maximum+1))
    return frozenset(lengths)


def avoids(spectra):
    total = {0}
    for spectrum in spectra:
        total = {a+b for a in total for b in spectrum}
    return not (total & FORBIDDEN)


def local_constraints(cases):
    options = set()
    pointed = []
    for a in cases:
        size = sum(CELLS[s[0]][0] for s in a)
        for d in (1,2):
            spectrum = transit(a,d)
            options.add((size,d,spectrum))
            pointed.append((size,d,spectrum,tuple(s[0] for s in a)))
    for left,right in product(pointed,repeat=2):
        if avoids((left[2],right[2])):
            assert left[1] != right[1]
            for size,dist,_,kinds in (left,right):
                assert size == 6 and (kinds.index(1) in (0,dist)) == (dist == 2)
    count = {}
    for n in (3,4):
        count[n] = 0
        for choices in combinations_with_replacement(list(options),n):
            if avoids([s for _,_,s in choices]):
                count[n] += 1
                heavy = sum(size==14 for size,_,_ in choices)
                if n == 3:
                    assert heavy <= 1 and all(size==14 or d==2 for size,d,_ in choices)
                else:
                    assert heavy == 1
    print(f'Squares: {len(cases)} labelled cases, {len(options)} transit classes, '
          f'{count[3]} triangle and {count[4]} quadrilateral transit multisets survive.')


def supports(n,d):
    """Generate simple supports with a fixed labelled matching of doubled edges."""
    doubles = {(2*i, 2*i+1) for i in range(d)}
    # Each of the 2d endpoints already used two of its four external links.
    def extend(v, edges, remaining):
        if v == n:
            yield edges
            return
        k = remaining[v]
        candidates = [w for w in range(v+1,n) if remaining[w] and (v,w) not in doubles]
        for others in combinations(candidates,k):
            r = remaining.copy()
            for w in others:
                r[w] -= 1
            yield from extend(v+1, edges | {(v,w) for w in others}, r)
    yield from extend(0,doubles,[2 if v<2*d else 4 for v in range(n)])


def census_case(n,d,edges):
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    def tours(k):
        for vs in combinations(range(n),k):
            for tail in permutations(vs[1:]):
                seq = (vs[0],)+tail
                if seq[1]<seq[-1] and all(seq[i-1] in adj[seq[i]] for i in range(k)):
                    yield seq
    triangles = list(tours(3))
    squares = list(tours(4))
    # A triangle containing a doubled edge cannot use opposite corners for both
    # choices of that edge at the order-6 endpoint.
    if any(i<2*d and (i^1) in tri for tri in triangles for i in tri):
        return False
    for mask in range(1 << (n-2*d)):
        heavy = {i for i in range(2*d,n) if mask & (1 << (i-2*d))}
        if any(len(heavy.intersection(t))>1 for t in triangles):
            continue
        if any(len(heavy.intersection(t))!=1 for t in squares):
            continue
        choices = []
        for i in range(n):
            if i in heavy:
                choices.append({False,True})
                continue
            # At doubled endpoints -1 names the second incidence to the mate.
            incidences = sorted(adj[i])+([-1] if i<2*d else [])
            assert len(incidences) == 4
            a,b,c,e = incidences
            required = {frozenset(set(t)-{i}) for t in triangles if i in t}
            permitted = set()
            for q,r,s in ((b,c,e),(c,b,e),(e,b,c)):
                opposite = {frozenset((a,q)),frozenset((r,s))}
                if required <= opposite:
                    permitted.add(frozenset((i^1,-1)) in opposite)
            choices.append(permitted)
        if all(choices) and all(any(x!=y for x in choices[2*i] for y in choices[2*i+1])
                                for i in range(d)):
            return True
    return False


def main():
    p = oriented_profiles()
    check_contraction(p)
    local_constraints(square_cases(p))
    for n in range(1,8):
        total = survivors = 0
        for d in range(n//2+1):
            for edges in supports(n,d):
                total += 1
                survivors += census_case(n,d,edges)
        print(f'{n} squares: {total} simple supports with the doubled matching fixed; {survivors} survivors.')
        assert not survivors
    # An explicit 4-regular girth-six support tests that the constraints can
    # in fact accept a graph at larger order. This is the cyclic incidence
    # graph of the order-three projective plane.
    incidence = {(p,13+(p+s)%13) for p in range(13) for s in (0,1,3,9)}
    assert census_case(26,0,incidence)
    print('Positive control: the 26-vertex girth-six quotient passes these local constraints.')


if __name__ == '__main__':
    main()
