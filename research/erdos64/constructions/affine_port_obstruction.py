"""Verify fourteen-step word certificates on García's affine Cayley bases."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

# g maps x to a*x+1. G denotes its inverse, and t maps x to -x.
CASES = {
    23: (5, 'ggggtGGGtgtGGt', 'ggtgtGGtGtgtGt'),
    29: (3, 'ggtgggtGGGGtGt', 'ggtGtGtGtGtgtg'),
    37: (5, 'ggtGGtgggtGGGt', 'ggtGtGtggtGtGt'),
}


def product(left, right, p):
    a, b = left
    c, d = right
    return a*c % p, (a*d+b) % p


def verify_case(p, a, first, second):
    identity = (1, 0)
    inverse = pow(a, -1, p)
    ports = {'g': (a, 1), 'G': (inverse, -inverse % p), 't': (p-1, 0)}
    assert product(ports['g'], ports['G'], p) == identity
    assert product(ports['t'], ports['t'], p) == identity
    for word, expected in ((first, (4, 4, 6)), (second, (6, 6, 2))):
        assert len(word) == 14
        v = identity
        path = []
        for letter in word:
            path.append(v)
            v = product(v, ports[letter], p)
        assert v == identity and len(set(path)) == len(path)
        counts = Counter()
        for i, v in enumerate(path):
            outside, = (label for label, generator in ports.items()
                        if product(v, generator, p) not in (path[i-1], path[(i+1) % 14]))
            counts[outside] += 1
        assert tuple(counts[j] for j in 'gGt') == expected

    # Construct the graph6 in the author's lexicographic labeling for comparison.
    vertices = [(c, d) for c in range(1, p) for d in range(p)]
    index = {v: i for i, v in enumerate(vertices)}
    adjacency = [{index[product(v, s, p)] for s in ports.values()} for v in vertices]
    assert all(len(row) == 3 and all(i in adjacency[j] for j in row)
               for i, row in enumerate(adjacency))
    n = len(vertices)
    data = bytearray([126, 63+(n >> 12), 63+((n >> 6) & 63), 63+(n & 63)])
    bits = value = 0
    for j in range(n):
        for i in range(j):
            bits += 1
            value = 2*value + (i in adjacency[j])
            if bits == 6:
                data.append(63+value)
                bits = value = 0
    if bits:
        data.append(63+(value << (6-bits)))
    return bytes(data) + b'\r\n'


if __name__ == '__main__':
    for prime, entry in CASES.items():
        graph = verify_case(prime, *entry)
        if len(sys.argv) > 1:
            supplied = Path(sys.argv[1]) / f'agl_{prime}_g14.g6'
            assert supplied.read_bytes() == graph
        print(prime, prime*(prime-1), sha256(graph).hexdigest())
