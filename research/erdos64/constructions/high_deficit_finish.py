"""Complete every surviving (projection, host order) in the deficit-eight ledger."""
import argparse
import csv
import gzip
from functools import lru_cache
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


@lru_cache(None)
def expected_orders(h, e, excess, pack, fives, bipartite, active):
    from high_deficit_bound import demands
    d = 2*h - e
    if d not in (7, 8):
        return {}
    z = 8-d
    low = max(41, 3*h+11, h+e+z+2*d+excess)
    internal = 10*pack//3 if bipartite else (11*pack+4*fives)//3
    high = min(51 if d == 7 else 59, h+e+4*z+active+internal)
    orders = {}
    for order in range(low, high+1):
        options = demands(h, d, pack, fives, bipartite, order)
        if options:
            orders[order] = options
    return orders


def load_cases(ledger):
    cases = []
    opener = gzip.open if ledger.suffix == '.gz' else open
    with opener(ledger, 'rt', newline='') as stream:
        rows = csv.DictReader(stream, delimiter='\t')
        count = 0
        for count, row in enumerate(rows, 1):
            if int(row['id']) != count:
                raise ValueError(f'Missing or duplicate projection at {count}')
            seed = list(map(int, row['projection'].split()))
            if seed[:2] != [int(row['h']), int(row['e'])] or len(seed) != 2 + 2*seed[1]:
                raise ValueError(f'Invalid projection {count}')
            excess = sum(max(0, degree-4) for degree in Counter(seed[2:]).values())
            expected = expected_orders(*seed[:2], excess, int(row['pack']), int(row['fives']),
                                       int(row['bipartite']), int(row['active_edges']))
            seen = set()
            profiles = [] if row['orders'] == '-' else row['orders'].split(',')
            for profile in profiles:
                n, alternatives, calls, demand = profile.split(':')
                order = int(n)
                if order in seen or order not in expected or int(alternatives) != len(expected[order]) or int(calls) < 0:
                    raise ValueError(f'Invalid host order at projection {count}')
                seen.add(order)
                if demand != '-':
                    if tuple(map(int, demand.split('.'))) not in expected[order]:
                        raise ValueError(f'Unknown surviving demand for projection {count}')
                    inputs = ' '.join((n, row['pack'], row['fives'], row['bipartite'], row['projection']))
                    cases.append((count, order, inputs))
            if expected.keys() != seen:
                raise ValueError(f'Missing host orders for projection {count}, rerun with --minimum 41')
    if count != 9382:
        raise ValueError(f'Expected 9,382 projected graphs, found {count}')
    return cases


def run_case(executable, case):
    identifier, order, inputs = case
    result = subprocess.run([executable], input=inputs+'\n', text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f'Projection {identifier}, order {order}: {result.stdout.strip()}')
    witness, shapes, states, assignments, echo = result.stdout.strip().split(' ', 4)
    if witness != '0' or inputs != echo:
        raise ValueError(f'Unexpected verifier output for projection {identifier}')
    return identifier, order, int(shapes), int(states), int(assignments), inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('ledger', type=Path, help='complete output of high_deficit_bound.py --minimum 41')
    parser.add_argument('output', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    cases = load_cases(args.ledger)
    executable = args.executable.resolve()
    totals = Counter()
    with args.output.open('w', newline='') as output, ThreadPoolExecutor(args.jobs) as pool:
        writer = csv.writer(output, delimiter='\t', lineterminator='\n')
        writer.writerow(('id', 'order', 'shape_prefixes', 'states', 'component_calls', 'input'))
        for row in pool.map(lambda case: run_case(executable, case), cases):
            writer.writerow(row)
            totals[row[1]] += 1
    print('Completed projections by host order:', sorted(totals.items()))


if __name__ == '__main__':
    main()
