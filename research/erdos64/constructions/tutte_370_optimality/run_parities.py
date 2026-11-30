#!/usr/bin/env python3
"""Run every all-long parity orbit, retaining formulas and checked traces."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from cycle_parity import parity_representatives, weight
from encode import all_cycles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir()
    representatives = parity_representatives(*all_cycles())
    (args.output / "orbits.json").write_text(json.dumps(representatives) + "\n")
    here = Path(__file__).resolve().parent
    for i, (mask, count) in enumerate(representatives):
        name = f"orbit{i:02}"
        print(name, "even cycles", 90 - weight(mask), "orbit size", count,
              "mask", mask, flush=True)
        proc = subprocess.run([sys.executable, str(here / "run.py"), str(args.output / name),
                               "--solver", str(args.solver), "--checker", str(args.checker),
                               "--mode", "long", "--length", "8", "--parity", str(mask)])
        log = args.output / name / "round00.check.log"
        if proc.returncode or not log.exists() or "empty clause verified" not in log.read_text():
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
