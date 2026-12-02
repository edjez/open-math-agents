#!/usr/bin/env python3
"""Check the five Lean files against a pinned Mathlib Lake project."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="Lake project with the pinned Mathlib")
parser.add_argument("--lake", default=shutil.which("lake"))
args = parser.parse_args()
if not args.lake:
    parser.error("lake is required")
lake = Path(args.lake).resolve()
env = os.environ.copy()
env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
with tempfile.TemporaryDirectory(prefix="cage70-lean-") as build:
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [build, env.get("LEAN_PATH")]))
    command = [str(lake), "env", "lean"]
    version = subprocess.check_output(command + ["--version"], cwd=args.project, env=env, text=True)
    if "version 4.33.1" not in version:
        raise SystemExit("Expected Lean 4.33.1, got " + version.strip())
    print(version.strip(), flush=True)
    for name in ["Excess", "QuotientCensus", "IncidenceBridge", "Order64", "CageBound"]:
        print("Checking " + name + ".lean", flush=True)
        result = subprocess.run(command + ["-R", str(root), "-o", str(Path(build) / (name + ".olean")),
                                           str(root / (name + ".lean"))],
                                cwd=args.project, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        if name in ("Order64", "CageBound"):
            theorem = "no_32_incidence" if name == "Order64" else "order_ge_66"
            expected = "'Cage70." + theorem + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in result.stdout:
                raise SystemExit("Axiom audit failed for " + theorem)
