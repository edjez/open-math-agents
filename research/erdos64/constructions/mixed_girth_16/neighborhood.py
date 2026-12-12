"""Search complete local neighborhoods for lower-order H7/H15 assignments."""
import argparse
from pathlib import Path
import random
from collections import defaultdict

import numpy as np
from ortools.sat.python import cp_model


TRANSIT = np.array([[4 + 2 * (t == p) if t < 3 else 3 + (t - 3 == p)
                     for p in range(3)] for t in range(6)], dtype=np.int64)


def ball(adj, root, radius):
    group = {root}
    for _ in range(radius):
        group.update({w for v in group for w in adj[v]})
    return group


def improve(types, groups, group):
    model = cp_model.CpModel()
    group = sorted(group)
    large, costs = {}, {}
    for v in group:
        large[v] = model.new_bool_var(f'large{v}')
        row = [model.new_int_var(3, 6, f'cost{v}_{p}') for p in range(3)]
        model.add_allowed_assignments([large[v], *row],
            [[int(t < 3), *TRANSIT[t].tolist()] for t in range(6)])
        costs.update({3*v+p: row[p] for p in range(3)})
        model.add_hint(large[v], int(types[v] < 3))
        for p in range(3):
            model.add_hint(row[p], int(TRANSIT[types[v],p]))
    model.add(sum(large.values()) < sum(types[v] < 3 for v in group))
    current = TRANSIT[types].ravel()
    fixed = current.copy()
    flexible = np.zeros(len(current), dtype=bool)
    for vp in costs:
        fixed[vp] = 0
        flexible[vp] = True
    bounds = fixed + 3*flexible
    constraints = {}
    for cycles in groups:
        selected = cycles[bounds[cycles].sum(axis=1) < 65]
        for cycle in selected:
            terms = tuple(sorted(cycle[flexible[cycle]].tolist()))
            need = 65 - int(fixed[cycle].sum())
            constraints[terms] = max(need, constraints.get(terms, 0))
    for terms, need in constraints.items():
        model.add(sum(costs[vp] for vp in terms) >= need)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(solver.status_name(status))
    result = types.copy()
    for v in group:
        row = [solver.value(costs[3*v+p]) for p in range(3)]
        result[v] = next(t for t in range(6) if TRANSIT[t].tolist() == row)
    # Complete enumeration through length 21 suffices, as each H7/H15 visit costs at least 3.
    for cycles in groups:
        assert TRANSIT[result].ravel()[cycles].sum(axis=1).min() >= 65
    assert (result < 3).sum() < (types < 3).sum()
    return result


def main():
    p = argparse.ArgumentParser()
    p.add_argument('graph', type=Path)
    p.add_argument('cycles', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('radius', type=int)
    p.add_argument('seed', type=int)
    p.add_argument('--initial-ports', type=Path)
    args = p.parse_args()
    data = np.loadtxt(args.graph, skiprows=1, dtype=int)
    adj = data[:,:3].tolist()
    types = data[:,3].copy() if args.initial_ports is None else np.loadtxt(args.initial_ports, dtype=int)
    assert len(types) == len(adj) and (types >= 0).all() and (types < 6).all()
    groups = defaultdict(list)
    with args.cycles.open() as f:
        for line in f:
            row = list(map(int, line.split()))
            groups[len(row)].append(row)
    groups = [np.asarray(rows, dtype=np.int32) for rows in groups.values()]
    rng = random.Random(args.seed)
    roots = list(range(len(types)))
    while True:
        improved = False
        rng.shuffle(roots)
        for i, root in enumerate(roots):
            result = improve(types, groups, ball(adj,root,args.radius))
            if result is not None:
                types = result
                order = int(7*len(types) + 8*(types<3).sum())
                contents = ' '.join(map(str, types))+'\n'
                record = args.output.with_name(f'{args.output.stem}-{order}.ports')
                record.write_text(contents)
                args.output.write_text(contents)
                print(f'root {root}, order {order}', flush=True)
                improved = True
            if (i+1)%100 == 0:
                print(f'checked {i+1}/{len(types)}', flush=True)
        if not improved:
            break


if __name__ == '__main__':
    main()
