"""Find or check a positive-integer incidence cover of the base's shortest cycles."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path


def read_cycles(path):
    with path.open() as f:
        return [row for line in f if len(row := [int(s) for s in line.split()]) == 16]


def class_rows(cycles, n):
    counts = Counter(p for cycle in cycles for p in cycle)
    def tag(p):
        v=p//3
        return (tuple(sorted(counts[3*v+i] for i in range(3))), counts[p])
    signatures = [tuple(sorted(tag(p) for p in cycle)) for cycle in cycles]
    names = {sig:j for j,sig in enumerate(sorted(set(signatures)))}
    classes = [names[sig] for sig in signatures]
    incidence = [Counter() for _ in range(3*n)]
    for cycle,c in zip(cycles,classes):
        for p in cycle:
            incidence[p][c] += 1
    return classes, incidence, len(names)


def find_weights(incidence,nclasses):
    from ortools.sat.python import cp_model
    model = cp_model.CpModel()
    ws = [model.new_int_var(0, 10000, f'w{i}') for i in range(nclasses)]
    total = model.new_int_var(1, 1000000, 'total')
    rows = sorted({tuple(sorted(row.items())) for row in incidence})
    for row in rows:
        model.add(sum(ws[i]*v for i,v in row) == total)
    model.minimize(total)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    result = solver.solve(model)
    print('classes', nclasses, 'distinct rows', len(rows), solver.status_name(result),flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return [solver.value(w) for w in ws]


def parity_bound(cycles):
    # At an antipodal pair, two length-eight paths form each selected cycle.
    # When three paths occur in all three pairs, at least one cycle has even
    # edge-weight sum, whatever integer weights the expansion supplies.
    endpoints = defaultdict(dict)
    for index,cycle in enumerate(cycles):
        vs = [p//3 for p in cycle]
        for start in range(8):
            rotated = vs[start:] + vs[:start]
            left = tuple(rotated[:9])
            right = tuple([rotated[0]] + rotated[:7:-1])
            assert len(left)==len(right)==9 and left[-1]==right[-1]
            if left[0]>left[-1]:
                left, right = left[::-1], right[::-1]
            key = left[0], left[-1]
            pair = tuple(sorted((left,right)))
            assert pair not in endpoints[key]
            endpoints[key][pair] = index
    theta_degree = Counter()
    theta_count = 0
    for pairs in endpoints.values():
        if len(pairs) < 3: continue
        paths = {path for pair in pairs for path in pair}
        assert len(paths)==3 and set(combinations(sorted(paths),2))==set(pairs)
        theta_count += 1
        theta_degree.update(pairs.values())
    assert len(theta_degree)==len(cycles) and set(theta_degree.values())=={2}
    assert theta_count == 2808
    return (theta_count+1)//2


def main():
    p = argparse.ArgumentParser()
    p.add_argument('cycles',type=Path)
    p.add_argument('certificate',type=Path)
    p.add_argument('--find',action='store_true')
    args=p.parse_args()
    n=702
    cycles=read_cycles(args.cycles)
    assert len(cycles) == 9828
    classes,incidence,m = class_rows(cycles,n)
    if args.find:
        ws=find_weights(incidence,m)
        if ws is None: return
        args.certificate.write_text(json.dumps(ws)+'\n')
    ws=json.loads(args.certificate.read_text())
    assert len(ws)==m and all(type(w) is int and w>=0 for w in ws) and any(ws)
    totals={sum(ws[c]*v for c,v in row.items()) for row in incidence}
    assert len(totals)==1
    size=totals.pop()
    total=sum(ws[i] for i in classes)
    assert 16*total == 3*n*size
    # A cell's three possible omitted ports have total transit 10 (H7) or 14 (H15).
    assert all(w in (0,1) for w in ws)
    even = parity_bound([cycle for cycle,c in zip(cycles,classes) if ws[c]])
    big=(65*total + even - 10*n*size + 4*size-1)//(4*size)
    print('weighted cycles',total,'per omitted port',size,'minimum even cycles',even,
          'minimum H15',big,'order bound',7*n+8*big)

if __name__=='__main__': main()
