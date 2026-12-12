"""Recompute the five order-10 symmetry cases for García's 930-vertex graph."""
from collections import Counter
from hashlib import sha256
from pathlib import Path

import ortools
from ortools.sat.python import cp_model

from affine_graph import VERTICES, graph6, multiply, omitted_ports, short_cycles

ROOT = Path(__file__).resolve().parent


def orbit(v):
    a, b = v
    return 3 * (b*pow(a, -1, 31) % 31) + (1, 5, 25).index(pow(a, 10, 31))


def inequalities():
    output = []
    for word in short_cycles():
        path = omitted_ports(word)
        # One group orbit of translates contributes ten equal rows.
        counts = Counter(tuple(sorted(3*orbit(multiply(h, v))+p for v, p in path)) for h in VERTICES)
        assert all(weight % 10 == 0 for weight in counts.values())
        output.append((len(word), [(row, counts[row]//10) for row in sorted(counts)]))
    return output


def solve(n, families):
    model = cp_model.CpModel()
    mark = [model.new_bool_var('mark'+str(i)) for i in range(279)]
    for j in range(93):
        model.add_exactly_one(mark[3*j:3*j+3])
    model.add(sum(mark[2::3]) == n)
    for length, rows in families:
        excess = []
        for row, weight in rows:
            outside = sum(mark[i] for i in row)
            if length == 14:
                extra = model.new_int_var(0, min(9, 93-4*n), 'extra')
                model.add(outside == 5+extra)
                excess.append(weight*extra)
            else:
                model.add(outside >= 33-2*length)
        if length == 14:
            model.add(sum(excess) == 93-4*n)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    status = solver.solve(model)
    print(n, 't-marked vertex orbits:', solver.status_name(status), flush=True)
    assert status == cp_model.INFEASIBLE


def main():
    data = (ROOT/'agl_31_g14.g6').read_bytes()
    assert graph6() == data
    print('OR-Tools', ortools.__version__)
    print('García graph6 SHA-256', sha256(data).hexdigest())
    subgroup = [(a, 0) for a in range(1, 31) if pow(a, 10, 31) == 1]
    assert len(subgroup) == 10
    for j in range(93):
        fiber = {v for v in VERTICES if orbit(v) == j}
        assert {multiply(h, min(fiber)) for h in subgroup} == fiber
    families = inequalities()
    for length, rows in families:
        assert sum(weight for _, weight in rows) == 93
        print('base length', length, 'distinct inequalities', len(rows))
    for n in range(19, 24):
        solve(n, families)


if __name__ == '__main__':
    main()
