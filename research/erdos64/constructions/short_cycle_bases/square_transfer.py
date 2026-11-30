#!/usr/bin/env python3
"""Test an exterior-independent square-to-two-cells transfer contraction."""

from collections import Counter
from itertools import product

from local_windows import FORBIDDEN, MINIMA, ORDERS


def routes(start, finish):
    """Give each route as (vertex, omitted incidence) pairs."""
    for step in (-1, 1):
        path = [(start, (1 - step) // 2)]
        vertex = (start + step) % 4
        while vertex != finish:
            path.append((vertex, 2))
            vertex = (vertex + step) % 4
        path.append((finish, (1 + step) // 2))
        yield path


def transits(types, start, finish):
    values = set()
    for path in routes(start, finish):
        lo = sum(MINIMA(types[v], j) for v, j in path)
        hi = sum(ORDERS[types[v]] for v, _ in path)
        values.update(range(lo, hi + 1))
    return values


def main():
    summaries = Counter()
    for types in product(range(8), repeat=4):
        order = sum(ORDERS[t] for t in types)
        cycle_low = sum(MINIMA(t, 2) for t in types)
        if any(cycle_low <= f <= order for f in FORBIDDEN):
            continue
        summaries[order, 'square assignments'] += 1
        for partner in (1, 2, 3):
            other = [v for v in (1, 2, 3) if v != partner]
            left_set = transits(types, 0, partner)
            right_set = transits(types, *other)
            for left, right in product(range(8), repeat=2):
                left_range = range(MINIMA(left, 2), ORDERS[left] + 1)
                right_range = range(MINIMA(right, 2), ORDERS[right] + 1)
                if set(left_range) <= left_set and set(right_range) <= right_set:
                    summaries[order, 'two-cell candidates'] += 1
    for order in sorted({n for n, _ in summaries}):
        print(order, 'expanded square vertices:', summaries[order, 'square assignments'],
              'admissible labelled square assignments and',
              summaries[order, 'two-cell candidates'], 'candidate two-cell transfers')
        assert summaries[order, 'two-cell candidates'] == 0


if __name__ == '__main__':
    main()
