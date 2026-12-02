#!/usr/bin/env python3
"""Run one disjoint portion of a ranked path layer; persist each completed verdict."""

import argparse
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time


def publish(path, content):
    if path.exists():
        if path.read_bytes() != content:
            raise ValueError(f"Existing receipt differs: {path}")
        return
    with path.open("xb") as dest:
        dest.write(content)
    if path.read_bytes() != content:
        raise ValueError(f"Receipt readback failed: {path}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("plan", type=Path)
    p.add_argument("binary", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("shard", type=int, choices=(0, 1))
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--native-output", type=Path)
    args = p.parse_args()
    plan = json.loads(args.plan.read_bytes())
    args.output.mkdir(exist_ok=True, parents=True)
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    n = plan["path_order"]
    listing = subprocess.check_output([str(binary), "49", str(n), "list"], text=True)
    rows = [list(map(int, line.split())) for line in listing.splitlines()]
    if rows != plan["ranks"]:
        raise ValueError("Rank executable disagrees with the audited checkpoint schedule")
    selected = plan["jobs"][args.shard::2]
    if len(set(selected)) != len(selected) or not all(0 <= i < len(rows) for i in selected):
        raise ValueError("Invalid job list")
    def run(i):
        name = f"case-{n:02d}-rank-{i:03d}.json"
        path = args.output / name
        if path.exists() or (args.native_output and (args.native_output / name).exists()):
            return
        start = time.monotonic()
        env = dict(os.environ, ERDOS64_TEST_REBASE_FUEL="0")
        proc = subprocess.run([str(binary), "49", str(n), str(i)], capture_output=True, text=True, env=env)
        words = proc.stdout.split()
        if (proc.returncode != 0 or proc.stderr or len(words) != 13 or words[0] != "closed"
                or list(map(int, words[1:6])) != [49, n, i, len(rows), rows[i][2]]
                or not all(x.isdecimal() for x in words[6:])):
            raise RuntimeError(f"Rank {n}/{i} stopped: {proc.returncode} {proc.stdout} {proc.stderr}")
        receipt = {"cap": 49, "n": n, "i": i, "binary": digest, "exit": 0, "stderr": "",
                   "output": proc.stdout.strip(), "seconds": time.monotonic() - start}
        publish(path, json.dumps(receipt, sort_keys=True).encode())
        print(f"closed {n}/{i}", flush=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for _ in pool.map(run, selected):
            pass
    print(f"finished shard {args.shard} of path {n}", flush=True)


if __name__ == "__main__":
    main()
