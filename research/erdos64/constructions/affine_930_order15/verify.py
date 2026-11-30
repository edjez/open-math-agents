"""Check the order-15 symmetry exclusion with integer arithmetic."""
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path

from affine_graph import VERTICES, graph6, multiply, omitted_ports, short_cycles

ROOT = Path(__file__).resolve().parent


def orbit(vertex):
    a, b = vertex
    return 2*(b*pow(a, -1, 31)%31) + int(pow(a, 15, 31) == 30)


def constraints():
    """A term 3*j+p counts when the mark in orbit j equals port p."""
    result = []
    for word in short_cycles():
        if len(word) > 15:
            continue
        path = omitted_ports(word)
        rows = {
            tuple(sorted(3*orbit(multiply(h, v))+p for v, p in path))
            for h in VERTICES
        }
        print('base length', len(word), 'distinct translated inequalities', len(rows))
        result.extend((33-2*len(word), Counter(row)) for row in sorted(rows))
    return result


def verify(tree, rows, domains):
    if tree[0] == 'L':
        score = [0]*186
        required = 0
        for term in tree[1:]:
            i, weight = (term, 1) if isinstance(term, int) else term
            assert 0 <= i < len(rows) and type(weight) is int and weight > 0
            bound, coefficients = rows[i]
            required += weight*bound
            for j, c in coefficients.items():
                score[j] += c*weight
        upper = sum(max(score[3*j+p] for p in allowed) for j, allowed in enumerate(domains))
        assert upper < required
        return 0, 1

    j = tree[0]
    assert type(j) is int and 0 <= j < len(domains)
    choices = domains[j]
    assert len(choices) > 1 and len(tree) == len(choices)+1
    branches, leaves = 1, 0
    for choice, child in zip(choices, tree[1:]):
        sub = domains.copy()
        sub[j] = [choice]
        b, l = verify(child, rows, sub)
        branches += b
        leaves += l
    return branches, leaves


def main():
    data = (ROOT/'agl_31_g14.g6').read_bytes()
    assert graph6() == data
    print('original graph6 SHA-256', sha256(data).hexdigest())
    subgroup = [(a, 0) for a in range(1, 31) if pow(a, 15, 31) == 1]
    assert len(subgroup) == 15
    fibers = {j: {v for v in VERTICES if orbit(v) == j} for j in range(62)}
    for j, fiber in fibers.items():
        seed = min(fiber)
        assert {multiply(h, seed) for h in subgroup} == fiber
    rows = constraints()
    assert len(rows) == 99
    domains = [[0, 1, 2] for _ in range(62)]
    fixed = []
    for bound, counts in rows:
        if len(counts) == 1:
            (idx, coefficient), = counts.items()
            assert coefficient >= bound > 0 and idx%3 == 2
            domains[idx//3] = [2]
            fixed.append(idx//3)
    assert sorted(fixed) == [52, 53]
    tree = json.loads(lzma.decompress((ROOT/'order15-tree.json.xz').read_bytes()))
    splits, leaves = verify(tree, rows, domains)
    print('fixed t-mark orbits:', sorted(fixed))
    print('verified', splits, 'ternary splits and', leaves, 'integer contradictions')
    print('Every order-15 invariant marking has a base 14- or 15-cycle that lifts to 64.')


if __name__ == '__main__':
    main()
