#!/usr/bin/env python3
"""Recompute the case split and formulas, then independently replay all LRAT traces."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from audit_coverage import coverage, spectra
from encode import encode


ROOT = Path(__file__).resolve().parent
RECEIPT = re.compile(r"input clauses (\d+), RUP steps (\d+), empty clause verified")


def sha256(file):
    result = hashlib.sha256()
    with file.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def cases():
    _, _, orbits, _ = coverage()
    result = [("upper", "check-upper", "upper", 10, None),
              ("lower", "check-lower", "lower", 10, None)]
    result.extend((f"orbit{i:02}", f"all-parities/orbit{i:02}", "long", 8, mask)
                  for i, (mask, _) in enumerate(orbits))
    return result


def capture(entries):
    output = []
    for label, folder, _, _, _ in entries:
        parent = ROOT / folder
        # Each selected branch's first formula terminated with a checked refutation.
        stem = (parent / "round00").with_suffix
        m = RECEIPT.search(stem(".check.log").read_text())
        assert m, folder
        cnf, trace = stem(".cnf"), stem(".lrat")
        output.append({"case": label, "cnf_sha256": sha256(cnf), "lrat_sha256": sha256(trace),
                       "clauses": int(m[1]), "rup_steps": int(m[2]), "lrat_bytes": trace.stat().st_size})
    return output


def audit(entries, receipts, compiler):
    assert [x["case"] for x in receipts] == [x[0] for x in entries]
    with tempfile.TemporaryDirectory(prefix="tutte-certificate-") as folder:
        temp = Path(folder)
        checker = temp / "lrat_rup"
        subprocess.run([compiler, "-std=c++17", "-O2", str(ROOT / "lrat_rup.cpp"), "-o", str(checker)],
                       check=True)
        for (label, folder, mode, length, mask), expected in zip(entries, receipts):
            case = ROOT / folder
            extra = json.loads((case / "round00.cycles.json").read_text())
            summary, _, _, chosen, _ = encode(369, length, mode, extra if mask is None else [],
                                                 parity=mask)
            assert [i for i, _ in chosen] == extra, label
            assert len(summary.clauses) == expected["clauses"], label
            generated = temp / "proof.cnf"
            summary.write(generated)
            assert sha256(generated) == expected["cnf_sha256"], label
            trace = case / "round00.lrat"
            if not trace.exists():
                with gzip.open(trace.with_suffix(".lrat.gz"), "rb") as source:
                    trace = temp / "proof.lrat"
                    with trace.open("wb") as out:
                        shutil.copyfileobj(source, out)
            assert trace.stat().st_size == expected["lrat_bytes"], label
            assert sha256(trace) == expected["lrat_sha256"], label
            result = subprocess.check_output([str(checker), str(generated), str(trace)], text=True)
            match = RECEIPT.search(result)
            assert match and int(match[1]) == expected["clauses"] and int(match[2]) == expected["rup_steps"], label
            print(label, result.strip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--capture", action="store_true", help="write the reference manifest from local proof outputs")
    args = parser.parse_args()
    manifest = ROOT / "manifest.json"
    entries = cases()
    spectra()
    if args.capture:
        manifest.write_text(json.dumps(capture(entries), indent=2) + "\n")
    audit(entries, json.loads(manifest.read_text()), args.compiler)
    from tutte_370 import verify
    verify()


if __name__ == "__main__":
    main()
