#!/usr/bin/env python3
"""Necessary cycle-window constraints for small Tutte–Coxeter replacements."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from tutte_370 import base_cycles, tutte_coxeter


class Cnf:
    def __init__(self):
        self.names = []
        self.clauses = []
        self.one = self.var("true")
        self.add(self.one)

    def var(self, name):
        self.names.append(name)
        return len(self.names)

    def add(self, *lits):
        if self.one in lits:
            if not self.clauses:  # The distinguished constant's unit clause.
                self.clauses.append((self.one,))
            return
        literals = tuple(dict.fromkeys(x for x in lits if x != -self.one))
        if any(-x in literals for x in literals):
            return
        self.clauses.append(literals)

    def iff_and(self, v, a, b):
        self.add(-v, a)
        self.add(-v, b)
        self.add(v, -a, -b)

    def iff_or(self, v, a, b):
        self.add(v, -a)
        self.add(v, -b)
        self.add(-v, a, b)

    def totalizer(self, lits, cap, label):
        """The return function at k is equivalent to sum(lits) >= k."""
        if len(lits) == 1:
            bits = (lits[0],)
        else:
            mid = len(lits) // 2
            left = self.totalizer(lits[:mid], cap, label + ".l")
            right = self.totalizer(lits[mid:], cap, label + ".r")
            bits = tuple(self.var(f"{label}>={k}")
                         for k in range(1, 1 + min(len(lits), cap)))
            for k in range(1, len(bits)):
                self.add(-bits[k], bits[k - 1])
            for a in range(min(mid, cap) + 1):
                for b in range(min(len(lits) - mid, cap - a) + 1):
                    self.add(-left(a), -right(b), bits[a + b - 1] if a + b else self.one)
                    if a + b < len(bits):
                        self.add(left(a + 1), right(b + 1), -bits[a + b])
        return lambda k: self.one if k <= 0 else bits[k - 1] if k <= len(bits) else -self.one

    def write(self, path):
        with path.open("w") as out:
            print("p cnf", len(self.names), len(self.clauses), file=out)
            for clause in self.clauses:
                print(*clause, 0, file=out)


def all_cycles():
    graph = tutte_coxeter()
    cycles = sorted(base_cycles(graph), key=lambda c: (len(c), c))
    assert len(set(cycles)) == len(cycles) == 41400
    assert len(graph) == 30 and all(len(row) == 3 for row in graph)
    return graph, cycles


def encode(order, max_length, mode, extra_cycles, selected=None, parity=None):
    cnf = Cnf()
    graph, cycles = all_cycles()
    try:
        cycle_indices = sorted(set(range(sum(len(c) <= max_length for c in cycles))) | set(extra_cycles))
        chosen_cycles = [(i, cycles[i]) for i in cycle_indices]
    except IndexError as err:
        raise ValueError("a selected cycle index is outside the cycle list") from err
    if any(i < 0 for i in cycle_indices):
        raise ValueError("a selected cycle index is negative")
    q3, q7, q15, special, extra4, extra56, size = [], [], [], [], [], [], []
    for v in range(len(graph)):
        a, b, c = (cnf.var(f"v{v}.order>={t}") for t in (3, 7, 15))
        q3.append(a)
        q7.append(b)
        q15.append(c)
        cnf.add(-b, a)
        cnf.add(-c, b)
        size.append([a, b, b, c, c, c, c])

        marks = [cnf.var(f"v{v}.mark{j}") for j in range(3)]
        special.append(marks)
        cnf.add(-b, *marks)
        for j in range(3):
            cnf.add(-marks[j], b)
        for i, j in combinations(marks, 2):
            cnf.add(-i, -j)

        fours, fives = [], []
        for j, mark in enumerate(marks):
            d, e = (cnf.var(f"v{v}.port{j}.minimum>={lo}") for lo in (4, 5))
            cnf.iff_or(d, c, mark)
            cnf.iff_and(e, c, mark)
            fours.append(d)
            fives.append(e)
        extra4.append(fours)
        extra56.append(fives)
    for v, t in (selected or ()):
        cnf.add(q3[v] if t != 7 else -q3[v])
        cnf.add(q7[v] if t < 6 else -q7[v])
        cnf.add(q15[v] if t < 3 else -q15[v])
        if t < 6:
            cnf.add(special[v][t % 3])

    maximum_units = (order - len(graph)) // 2
    budget = cnf.totalizer(sum(size, []), maximum_units + 1, "budget")
    cnf.add(-budget(maximum_units + 1))

    steps = []
    if parity is not None:
        assert order == 369 and max_length == 8 and mode == "long" and not extra_cycles
        allowance = 38 - (90 - bin(parity).count("1"))
        assert allowance >= 0 and allowance % 2 == 0
        for v in range(30):
            cnf.add(q3[v])
        has_triangle = cnf.var("one triangle")
        cnf.add(-has_triangle, *(-x for x in q7))
        for a in q7:
            cnf.add(has_triangle, a)
        for a, b in combinations(q7, 2):
            cnf.add(a, b)
        long_count = cnf.totalizer(q15, 21, "long count")
        cnf.add(long_count(19))
        cnf.add(-long_count(21))
        cnf.add(-has_triangle, long_count(20))
        cnf.add(has_triangle, -long_count(20))

    for i, cycle in chosen_cycles:
        length = len(cycle)
        lower = []
        upper = []
        for position, v in enumerate(cycle):
            omit, = set(graph[v]) - {cycle[position - 1], cycle[(position + 1) % length]}
            j = graph[v].index(omit)
            e = extra56[v][j]
            lower.extend([q3[v], q7[v], extra4[v][j], e, e])
            upper.extend(size[v])
        need = [power for power in (8, 16, 32) if power >= length]
        if not need:
            continue
        if parity is not None:
            minimum = 33 + (1 - ((parity >> i) & 1)) - length
            maximum = minimum + allowance
            lo = cnf.totalizer(lower, maximum + 1, f"c{i}.low")
            cnf.add(lo(minimum))
            cnf.add(-lo(maximum + 1))
            for t in range(minimum + 1, maximum, 2):
                cnf.add(-lo(t), lo(t + 1))
                steps.append(lo(t + 1))
            continue
        lo = cnf.totalizer(lower, 33 - length, f"c{i}.low")
        if mode == "long":
            cnf.add(lo(33 - length))
            continue
        hi = cnf.totalizer(upper, (32 - length + 1) // 2, f"c{i}.high")
        for power in need:
            cnf.add(lo(power + 1 - length), -hi((power - length + 1) // 2))
        if i == 0 and mode in ("upper", "lower", "pivot-long"):
            if mode == "upper":
                cnf.add(lo(17 - length))
                cnf.add(-hi((32 - length + 1) // 2))
            elif mode == "lower":
                cnf.add(lo(9 - length))
                cnf.add(-hi((16 - length + 1) // 2))
            else:
                cnf.add(lo(33 - length))
    if parity is not None and steps:
        slack = cnf.totalizer(steps, allowance // 2 + 1, "slack")
        cnf.add(-slack(allowance // 2 + 1))
    return cnf, graph, cycles, chosen_cycles, (q3, q7, q15, special)


def decode(model, variables):
    q3, q7, q15, special = variables
    return [next(j for j, x in enumerate(special[v]) if x in model) + (0 if q15[v] in model else 3)
            if q7[v] in model else 6 if q3[v] in model else 7 for v in range(len(q3))]


def model_from_file(path):
    return {int(token) for line in path.read_text().splitlines() if line.startswith("v ")
            for token in line.split()[1:] if int(token) > 0}


def failing_windows(graph, cycles, types):
    failures = []
    for i, cycle in enumerate(cycles):
        low = high = 0
        for k, v in enumerate(cycle):
            omit, = set(graph[v]) - {cycle[k - 1], cycle[(k + 1) % len(cycle)]}
            j = graph[v].index(omit)
            t = types[v]
            if t < 3:
                low += 4 + 2 * (j == t)
                high += 15
            elif t < 6:
                low += 3 + (j == t - 3)
                high += 7
            else:
                transit = 2 if t == 6 else 1
                low += transit
                high += 3 if t == 6 else 1
        choices = [d for d in (8, 16, 32) if low <= d <= high]
        if choices:
            failures.append((i, len(cycle), low, high, choices))
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--order", type=int, default=369)
    parser.add_argument("--length", type=int, default=10)
    parser.add_argument("--mode", choices=("all", "long", "upper", "lower", "pivot-long"), default="all")
    parser.add_argument("--extra", type=Path)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--control370", action="store_true")
    parser.add_argument("--parity", type=int)
    args = parser.parse_args()
    extras = list(map(int, args.extra.read_text().split())) if args.extra else []
    types = None
    if args.control370:
        from tutte_370 import TYPES
        types = list(enumerate(TYPES))
    results = encode(args.order, args.length, args.mode, extras, types, args.parity)
    cnf, graph, cycles, chosen, variables = results
    cnf.write(args.out)
    print(f"variables {len(cnf.names)} clauses {len(cnf.clauses)} cycles {dict(Counter(map(lambda e: len(e[1]), chosen)))}")
    if args.model:
        model = model_from_file(args.model)
        assignment = decode(model, variables)
        failures = failing_windows(graph, cycles, assignment)
        print("assignment", *assignment)
        print("bad cycles", len(failures))
        for i, length, low, high, choices in failures[:200]:
            print("bad", i, length, low, high, choices)


if __name__ == "__main__":
    main()
