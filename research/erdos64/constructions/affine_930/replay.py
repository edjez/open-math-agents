"""Audit García's order-930 graph, short cycles, and two symmetry-restricted refutations."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import lzma
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
VERTICES = [(a, b) for a in range(1, 31) for b in range(31)]
GENERATORS = [(7, 1), (9, 22), (30, 0)]
INVERSE = (1, 0, 2)


def multiply(left, right):
    a, b = left
    c, d = right
    return a*c % 31, (a*d+b) % 31


def index(vertex):
    a, b = vertex
    return 31*(a-1)+b


ADJ = [[index(multiply(v, g)) for g in GENERATORS] for v in VERTICES]


def short_cycles():
    """Store one word per orbit under translation, rotation and reversal."""
    words = set()

    def visit(v, path, word):
        for i, u in enumerate(ADJ[v]):
            if word and i == INVERSE[word[-1]]:
                continue
            w = word + (i,)
            if u == 0:
                if len(w) > 2 and i != INVERSE[w[0]]:
                    reverse = tuple(INVERSE[k] for k in reversed(w))
                    words.add(min(s[j:]+s[:j] for s in (w, reverse) for j in range(len(s))))
            elif len(w) < 16 and u not in path:
                visit(u, path | {u}, w)

    visit(0, {0}, ())
    return sorted(words, key=lambda w: (len(w), w))


def omitted_ports(word):
    v = 0
    path = []
    for j, port in enumerate(word):
        omitted, = set(range(3)) - {INVERSE[word[j-1]], port}
        path.append((VERTICES[v], omitted))
        v = ADJ[v][port]
    assert v == 0 and len(set(u for u, _ in path)) == len(path)
    return path


def graph6():
    n = len(VERTICES)
    bits = ''.join('1' if i in ADJ[j] else '0' for j in range(n) for i in range(j))
    bits += '0' * (-len(bits) % 6)
    header = [126, 63+(n>>12), 63+((n>>6)&63), 63+(n&63)]
    return bytes(header + [63+int(bits[i:i+6],2) for i in range(0,len(bits),6)]) + b'\r\n'


def variable(vertex, port, symmetry):
    a, b = vertex
    if symmetry == 'translation':
        return 3*(a-1)+port+1
    return 3*(b*pow(a, -1, 31)%31)+port+1


def constraints(words, symmetry):
    rows = set()
    actual_cycles = set()
    for w in words:
        path = omitted_ports(w)
        for h in VERTICES:
            image = [(multiply(h, v), port) for v, port in path]
            actual_cycles.add(tuple(sorted((index(u), k) for u, k in image)))
            terms = tuple(sorted(variable(u, k, symmetry) for u, k in image))
            rows.add((33-2*len(w), terms))
    assert Counter(map(len, actual_cycles)) == {14:1395, 15:62, 16:5580}
    return sorted(rows)


def encode(words, symmetry, filename):
    groups = 30 if symmetry == 'translation' else 31
    clauses = []
    last = 3*groups
    for j in range(groups):
        v = [3*j+i+1 for i in range(3)]
        clauses.append(v)
        clauses.extend([-x, -y] for x, y in combinations(v, 2))

    def add(*literals):
        if all(x is not True for x in literals):
            clauses.append([x for x in literals if x is not False])

    @lru_cache(None)
    def atleast(xs, minimum):
        nonlocal last
        if minimum <= 0:
            return True
        if len(xs) < minimum:
            return False
        if len(xs) == 1:
            return xs[0]
        yes = atleast(xs[1:], minimum-1)
        no = atleast(xs[1:], minimum)
        last += 1
        v = last
        add(-v, -xs[0], yes)
        add(-v, xs[0], no)
        return v

    rows = constraints(words, symmetry)
    for r, terms in rows:
        add(atleast(terms, r))
    with filename.open('w') as f:
        print('p cnf', last, len(clauses), file=f)
        for row in clauses:
            print(*row, 0, file=f)
    print(symmetry, len(rows), 'cycle constraints,', last, 'variables,', len(clauses), 'clauses', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker', type=Path, help='compiled lrat_rup.cpp executable')
    parser.add_argument('--write-cnf', type=Path, help='write the two deterministic formulas into this directory')
    parser.add_argument('--graph', type=Path, help='compare the graph directly with the deposited graph6')
    args = parser.parse_args()
    graph = graph6()
    assert sha256(graph).hexdigest() == '3c1c438e917ac66ddb3e2912b7ea0e6b242fe7f6271f90605aa6b08cced62aeb'
    if args.graph:
        assert args.graph.read_bytes() == graph
    words = short_cycles()
    for w in words:
        counts = Counter(p for _, p in omitted_ports(w))
        print(len(w), ''.join('gGt'[k] for k in w), tuple(counts[k] for k in range(3)))
    assert Counter(map(len, words)) == {14:2, 15:1, 16:7}
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        for symmetry in ('translation', 'point'):
            f = (args.write_cnf or scratch) / (symmetry + '.cnf')
            encode(words, symmetry, f)
            if args.checker:
                proof = scratch / 'proof.lrat'
                proof.write_bytes(lzma.decompress((ROOT / (symmetry + '.lrat.xz')).read_bytes()))
                subprocess.run([args.checker.resolve(), f, proof], check=True)


if __name__ == '__main__':
    main()
