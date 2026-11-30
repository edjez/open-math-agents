"""Check the order range left by the profile D+|L0|=8, with per-seed output."""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

import networkx as nx

from high_surplus_seeds import row
from high_vertex_density import next_order


def projections():
    graphs = [nx.empty_graph(1)]
    seeds = []
    levels = []
    while graphs:
        levels.append(len(graphs))
        seeds.extend(sorted(map(row, graphs)))
        graphs = next_order(graphs, 8)
    return seeds, levels + [0]


@lru_cache(None)
def other_cycles(pack, remaining, bipartite):
    """Maximum total length with at most this many non-pentagon cycles."""
    if not pack or not remaining:
        return 0
    best = 0
    for length in range(6, 3 * pack + 3):
        if not length & (length - 1) or (bipartite and length % 4):
            continue
        best = max(best, length + other_cycles(pack - length // 3, remaining - 1, bipartite))
    return best


def demands(h, d, p, fmax, bipartite, order):
    z = 8 - d
    e = 2 * h - d
    singles = order - h - e - z
    strands = (e + 3 * z) // 2
    candidates = set()
    for packed in range(p + 1):
        for on_paths in range(packed + 1):
            cycle_pack = packed - on_paths
            for fives in range(min(4, fmax, cycle_pack) + 1):
                capacity = 5 * fives + other_cycles(cycle_pack - fives, 4 - fives, bipartite)
                loss = 3 * on_paths + 2 * strands + capacity - singles
                if loss >= 0:
                    short = max(0, strands - on_paths - 3 * z)
                    candidates.add((short, min(loss, 2 * short), fives, packed - fives))

    def implies(strong, weak):
        k, loss, five, triples = strong
        l, allowed, fewer, extra = weak
        return (k >= l and min(loss, 2 * l) <= allowed and five >= fewer
                and triples + five - fewer >= extra)

    return sorted(q for q in candidates if not any(r != q and implies(q, r) for r in candidates))


def input_line(values):
    return ' '.join(map(str, values))


def run(exe, mode, lines):
    # Separate input storage lets us consume answers immediately, even when a
    # later projection takes longer. Output order is the input order.
    with tempfile.TemporaryFile(mode='w+') as data:
        for line in lines:
            print(input_line(line), file=data)
        data.seek(0)
        with subprocess.Popen([str(exe), mode], stdin=data, stdout=subprocess.PIPE,
                              text=True) as process:
            for line in process.stdout:
                yield tuple(map(int, line.split()))
            if process.wait():
                raise RuntimeError(f'{mode} verifier failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verifier', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--minimum', type=int, default=48, choices=range(41, 60), metavar='N')
    args = parser.parse_args()
    seeds, levels = projections()
    print('Projection levels from order one through first empty:', *levels, flush=True)
    native = args.verifier.resolve()
    profiles = list(run(native, 'profile', seeds))
    if len(profiles) != len(seeds):
        raise RuntimeError('wrong number of profiles')
    requests = []
    all_queries = []
    for seed, (pack, fives, bipartite, active) in zip(seeds, profiles):
        h, e = seed[:2]
        d = 2 * h - e
        z = 8 - d
        queries = {}
        if d in (7, 8):
            degrees = Counter(seed[2:])
            minimum = max(args.minimum, 3 * h + 11, h + e + z + 2 * d
                          + sum(max(0, v - 4) for v in degrees.values()))
            internal = 10 * pack // 3 if bipartite else (11 * pack + 4 * fives) // 3
            bound = min(51 if d == 7 else 59, h + e + z + 3 * z + active + internal)
            for n in range(bound, minimum - 1, -1):
                need = demands(h, d, pack, fives, bipartite, n)
                if need:
                    queries[n] = need
        all_queries.append(queries)
        if queries:
            request = list(seed) + [len(queries)]
            for n, need in queries.items():
                request.extend((n, len(need)))
                for condition in need:
                    request.extend(condition)
            requests.append(request)
    print('Projections needing placements:', len(requests), flush=True)
    reports = run(native, 'fragments', requests)
    attempted, surviving = Counter(), Counter()
    with args.output.open('w') as out:
        print('id\th\te\tpack\tfives\tbipartite\tactive_edges\torders\tprojection', file=out)
        for i, (seed, profile, queries) in enumerate(zip(seeds, profiles, all_queries), 1):
            entries = []
            for n, need in queries.items():
                rn, nr, success, states = next(reports)
                if (n, len(need)) != (rn, nr) or not 0 <= success <= nr:
                    raise RuntimeError('verifier request and result disagree')
                attempted[n] += 1
                surviving[n] += bool(success)
                detail = '.'.join(map(str, need[success-1])) if success else '-'
                entries.append(f'{n}:{nr}:{states}:{detail}')
            print(i, *seed[:2], *profile, ','.join(entries) or '-', input_line(seed),
                  sep='\t', file=out)
            if queries or i % 128 == 0:
                out.flush()
    if next(reports, None) is not None:
        raise RuntimeError('unexpected verifier result')
    for n in sorted(attempted):
        print(f'order {n}  tested {attempted[n]}  surviving {surviving[n]}')
    return int(any(surviving.values()))


if __name__ == '__main__':
    raise SystemExit(main())
