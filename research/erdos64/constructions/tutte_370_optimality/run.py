#!/usr/bin/env python3
"""Add sound cycle constraints until a checked refutation or a design is found."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from encode import encode, decode, model_from_file, failing_windows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--mode", choices=("all", "long", "upper", "lower", "pivot-long"), default="all")
    p.add_argument("--order", type=int, default=369)
    p.add_argument("--length", type=int, default=10)
    p.add_argument("--batch", type=int, default=150)
    p.add_argument("--parity", type=int)
    p.add_argument("--initial-cycles", type=Path)
    p.add_argument("--solver", type=Path, required=True)
    p.add_argument("--checker", type=Path, required=True)
    args = p.parse_args()
    args.output.mkdir()
    extra = set(json.loads(args.initial_cycles.read_text())) if args.initial_cycles else set()
    for sequence in range(1000):
        name = f"round{sequence:02}"
        cnf = args.output / (name + ".cnf")
        trace = args.output / (name + ".lrat")
        log = args.output / (name + ".log")
        formula, graph, cycles, included, primary = encode(args.order, args.length, args.mode, extra, parity=args.parity)
        record = args.output / (name + ".cycles.json")
        record.write_text(json.dumps([index for index, _ in included]) + "\n")
        write_start = time.monotonic()
        formula.write(cnf)
        print(name, "variables", len(formula.names), "clauses", len(formula.clauses),
              "cycles", len(included), "writing", round(time.monotonic()-write_start, 4), flush=True)
        del formula
        start = time.monotonic()
        with log.open("wb") as out:
            solve = subprocess.run([str(args.solver), "--lrat", str(cnf), str(trace)],
                                   stdout=out, stderr=subprocess.STDOUT)
        print(name, "exit", solve.returncode, "seconds", round(time.monotonic()-start, 3),
              "trace bytes", trace.stat().st_size if trace.exists() else 0, flush=True)
        if solve.returncode == 20:
            check_log = args.output / (name + ".check.log")
            with check_log.open("wb") as out:
                check = subprocess.run([str(args.checker), str(cnf), str(trace)], stdout=out, stderr=subprocess.STDOUT)
            print(check_log.read_text(), end="", flush=True)
            if check.returncode:
                return check.returncode
            for name, path in [("cnf", cnf), ("lrat", trace)]:
                sha = hashlib.sha256()
                with path.open("rb") as f:
                    for data in iter(lambda: f.read(1 << 20), b""):
                        sha.update(data)
                print(name, sha.hexdigest(), path.name, flush=True)
            return 0
        if solve.returncode != 10:
            return 1
        model = decode(model_from_file(log), primary)
        bad = failing_windows(graph, cycles, model)
        print(name, "sizes", {x: model.count(x) for x in range(8)}, "bad", len(bad), flush=True)
        (args.output / (name + ".types.json")).write_text(json.dumps(model) + "\n")
        if not bad:
            print("WITNESS", model, flush=True)
            return 0
        fresh = {index for index, *_ in bad[:args.batch]}
        assert fresh.isdisjoint(set(index for index, _ in included)), "solver model violates an encoded cycle"
        extra.update(fresh)
    return 2


if __name__ == "__main__":
    sys.exit(main())
