#!/usr/bin/env python3
"""Replay the local transit arithmetic in square_factor_exclusion.md."""

from collections import defaultdict
from itertools import combinations_with_replacement, product

from local_windows import FORBIDDEN, MINIMA, ORDERS
from square_transfer import transits


def interval(lo, hi):
    return frozenset(range(lo, hi + 1))


def sums(spectra):
    lengths = {0}
    for spectrum in spectra:
        lengths = {a + b for a in lengths for b in spectrum}
    return lengths


def square_assignments():
    for types in product(range(8), repeat=4):
        lo = sum(MINIMA(t, 2) for t in types)
        hi = sum(ORDERS[t] for t in types)
        if all(not lo <= d <= hi for d in FORBIDDEN):
            yield types, hi


def main():
    assignments = list(square_assignments())
    table = defaultdict(set)
    for types, order in assignments:
        for distance in (1, 2):
            table[order, distance].add(frozenset(transits(types, 0, distance)))
    expected = {
        (6, 1): {frozenset({2, 5, 6}), interval(3, 6)},
        (6, 2): {interval(3, 5), interval(4, 5)},
        (14, 1): {interval(3, 4) | interval(9, 14), interval(4, 6) | interval(9, 14),
                  interval(4, 14), interval(5, 14)},
        (14, 2): {interval(5, 11), interval(5, 13), interval(6, 11), interval(6, 13)},
    }
    assert dict(table) == expected
    print('16 labelled square assignments give the 12 claimed boundary transit sets.')

    for left_dist, right_dist in product((1, 2), repeat=2):
        surviving = 0
        for (left, a), (right, b) in product(assignments, repeat=2):
            joint = sums((transits(left, 0, left_dist), transits(right, 0, right_dist)))
            if not joint.isdisjoint(FORBIDDEN):
                continue
            assert left_dist != right_dist and a == b == 6
            for ts, distance in ((left, left_dist), (right, right_dist)):
                triangle, = (v for v in range(4) if ORDERS[ts[v]] == 3)
                assert (triangle in (0, distance)) == (distance == 2)
            surviving += 1
        print(f'Join endpoint distances {left_dist}, {right_dist}: {surviving} surviving assignments.')

    options = [(order, distance, spectrum) for (order, distance), spectra in sorted(table.items())
               for spectrum in sorted(spectra, key=lambda values: tuple(sorted(values)))]
    for n in (3, 4):
        surviving = 0
        for choices in combinations_with_replacement(options, n):
            if not sums(spectrum for _, _, spectrum in choices).isdisjoint(FORBIDDEN):
                continue
            count14 = sum(order == 14 for order, _, _ in choices)
            if n == 3:
                assert count14 <= 1
                assert all(order == 14 or distance == 2 for order, distance, _ in choices)
            else:
                assert count14 == 1
            surviving += 1
        print(f'{n}-cycles in the quotient: {surviving} surviving transit multisets.')


if __name__ == '__main__':
    main()
