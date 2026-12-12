"""Reconstruct García’s affine graph and enumerate its simple short-cycle words."""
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


