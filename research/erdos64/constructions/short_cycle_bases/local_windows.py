#!/usr/bin/env python3
"""Enumerate valid short-cycle windows for the five three-port cells."""

from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import runpy

CELLS = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'cubic_bases_30/f5-library.py'))
FORBIDDEN = (4, 8, 16, 32)
ORDERS = CELLS['orders']
MINIMA = CELLS['costs']
VISITS = sorted({(ORDERS[t], MINIMA(t, j)) for t in range(8) for j in range(3)})


def feasible_windows(length):
    for visits in combinations_with_replacement(VISITS, length):
        lower = sum(low for _, low in visits)
        upper = sum(order for order, _ in visits)
        if all(not lower <= forbidden <= upper for forbidden in FORBIDDEN):
            yield visits, lower, upper


def main():
    for length in range(3, 7):
        cases = list(feasible_windows(length))
        by_cell_orders = Counter(tuple(order for order, _ in visits) for visits, _, _ in cases)
        print(f'{length}-cycles: {len(cases)} feasible visit multisets, {len(by_cell_orders)} feasible order multisets')
        for visits, lower, upper in cases:
            print(' ', ' '.join(f'{low}/{order}' for order, low in visits), f'[{lower},{upper}]')


if __name__ == '__main__':
    main()
