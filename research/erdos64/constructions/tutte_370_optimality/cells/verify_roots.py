"""Independently verify all retained masks and the four rooted isomorphism classes."""
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def graph6(record):
    order = ord(record[0]) - 63
    bits = ''.join(f'{ord(c) - 63:06b}' for c in record[1:])
    edges = [set() for _ in range(order)]
    offset = 0
    for v in range(order):
        for w in range(v):
            if bits[offset] == '1':
                edges[v].add(w)
                edges[w].add(v)
            offset += 1
    return edges


def check_root(record, root):
    adj = graph6(record)
    ports = sorted(adj[root])
    vertices = set(range(len(adj))) - {root}

    # Enumerate walks with no repeated vertices directly on the deleted graph.
    def paths(path):
        yield path
        for v in (adj[path[-1]] & vertices) - set(path):
            yield from paths(path + (v,))

    transits = {}
    for start in sorted(vertices):
        for path in paths((start,)):
            if len(path) in (4, 8, 16) and start in adj[path[-1]]:
                raise ValueError('forbidden cycle in a retained deletion')
            if start in ports and path[-1] in ports and path[-1] > start:
                pair = (start, path[-1])
                transits[pair] = transits.get(pair, 0) | (1 << len(path))
    return tuple(transits[pair] for pair in sorted(transits))


def same_root_orbit(record, first, second):
    adj = graph6(record)
    if first == second:
        return True
    # Repeated roots occur only on 4 or 8 vertices in the supplied output.
    other = [v for v in range(len(adj)) if v != first]
    targets = [v for v in range(len(adj)) if v != second]
    for possible in permutations(targets):
        image = {first: second, **dict(zip(other, possible))}
        if all({image[w] for w in adj[v]} == adj[image[v]] for v in image):
            return True
    return False


def verify():
    representatives = {}
    roots = 0
    for line in (HERE / 'census.log').read_text().splitlines():
        fields = line.split()
        if fields[0] != 'root':
            continue
        _, order, _, record, root, *masks = fields
        root = int(root)
        masks = tuple(map(int, masks))
        if check_root(record, root) != masks:
            raise ValueError(f'path-mask mismatch at {record} / {root}')
        signature = (int(order), tuple(sorted(masks)))
        if signature in representatives:
            witness, earlier = representatives[signature]
            if witness != record or not same_root_orbit(record, earlier, root):
                raise ValueError('repeated signature without a verified rooted isomorphism')
        else:
            representatives[signature] = record, root
        roots += 1
    print(f'{roots} retained roots, {len(representatives)} rooted isomorphism classes')


if __name__ == '__main__':
    verify()
