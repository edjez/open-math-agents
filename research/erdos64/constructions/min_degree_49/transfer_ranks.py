#!/usr/bin/env python3
"""Combine native order-49 receipts with ambient-independent order-48 rank closures."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile

from seal_snapshot import CASE, case_name, check_case, read_checked_archive, require

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_ranked_archive import audit as audit_previous


# Source hashes identify the two reviewed drivers and the shared path engine.
# The width of the (unmarked, unused) memoization key and the cap argument
# guard are the only differences between the two drivers.
ENGINE_SHA = "fe86e9cb390eef0e3181a3656701aa090e52c0aa78a66a8e5f075fd9a8fd6cc1"
DRIVER_48 = "a9ec5df082938d6ed0fc46c2607297b93900250669687ba9749c0ffb3057464d"
DRIVER_49 = "f2b6a7990cd3b462ec2dba20393825d72504e271136939b00a45b2b66c31e95b"


def verify_source(source, expected_driver):
    with tarfile.open(fileobj=io.BytesIO(source)) as archive:
        for name, digest in (("verify_marked_paths.cpp", ENGINE_SHA), ("rank.cpp", expected_driver)):
            data = archive.extractfile("cedar-ranked/" + name).read()
            require(hashlib.sha256(data).hexdigest() == digest, f"unreviewed {name}")


def combine(previous, checkpoint, extras):
    require(__debug__, "run the verifier without Python optimization")
    verified = audit_previous(previous)
    require(verified["cap"] == 48 and verified["sha256"] ==
            "2fea05e2151b65ddda91947e4f2b2faf351b1ce2e5ee2c3a4ae94b0d79ed3ff7",
            "expected the published order-48 archive")
    # Rebuild the rank generator locally and verify the checkpoint's coverage.
    subprocess.run([sys.executable, str(Path(__file__).with_name("seal_snapshot.py")),
                    "audit", str(checkpoint)], check=True, stdout=subprocess.DEVNULL)
    current = read_checked_archive(checkpoint)
    verify_source(current["source.tar.gz"], DRIVER_49)
    current_build = json.loads(current["build.json"])
    schedule = {n: json.loads(current[f"ranks-{n}.json"]) for n in range(44, 50)}
    native = {name for name in current if CASE.fullmatch(name)}
    for name in native:
        check_case(name, json.loads(current[name]), current_build, schedule)
    outcomes = {name: json.loads(current[name])["output"] for name in native}
    supplemental = set()
    for directory in extras:
        require(directory.is_dir(), f"additional rank directory missing: {directory}")
        if (directory / "build.json").exists():
            build = json.loads((directory / "build.json").read_bytes())
            require(build["sources"] == current_build["sources"], "supplemental sources differ")
            require(hashlib.sha256((directory / "rank.arm64").read_bytes()).hexdigest() ==
                    build["rank_sha256"], "Mac binary differs")
            for value in build["cross_architecture_controls"].values():
                words = value.split()
                require(outcomes[case_name(int(words[2]), int(words[3]))] == value,
                        "Mac control disagrees with original Cedar record")
        else:
            build = current_build
        for path in sorted(directory.glob("case-*.json")):
            receipt = json.loads(path.read_bytes())
            check_case(path.name, receipt, build, schedule)
            outcome = receipt["output"]
            require(outcomes.get(path.name, outcome) == outcome, f"independent replay differs: {path.name}")
            outcomes[path.name] = outcome
            supplemental.add(path.name)
    covered = set(outcomes)
    inherited, matches = [], []
    with tarfile.open(previous) as archive:
        verify_source(archive.extractfile("source.tar.gz").read(), DRIVER_48)
        for n in range(44, 49):
            old_schedule = json.load(archive.extractfile(f"ranks-{n}.json"))
            require(old_schedule == schedule[n], f"different chord rank order at {n}")
            for i in range(len(old_schedule)):
                name = case_name(n, i)
                source = json.load(archive.extractfile(name))
                words = source["output"].split()
                if int(words[9]) != 0:  # residual_start, immediately before residual_visit
                    continue
                require(int(words[10]) == 0, f"inconsistent residual counters: {name}")
                inherited.append(name)
                if name in outcomes:
                    newer = outcomes[name].split()
                    require(words[2:] == newer[2:], f"ambient-independent counters differ: {name}")
                    matches.append(name)
                covered.add(name)
    expected = {case_name(n) for n in range(1, 44)}
    expected.update(case_name(n, i) for n, ranks in schedule.items() for i in range(len(ranks)))
    require(native <= expected and len(expected) == 4217, "unexpected job inventory")
    by_order = {}
    for n, ranks in schedule.items():
        ids = [case_name(n, i) for i in range(len(ranks))]
        by_order[n] = {"total": len(ids), "covered": sum(name in covered for name in ids),
                       "admitted_prefix": next((i for i, name in enumerate(ids) if name not in covered), len(ids))}
    return {"previous_sha256": verified["sha256"], "checkpoint_sha256": hashlib.sha256(checkpoint.read_bytes()).hexdigest(),
            "checkpoint_native_receipts": len(native), "extra_rank_ids": len(supplemental),
            "distinct_native_receipts": len(outcomes), "transferable_ranks": len(inherited),
            "overlap_with_matching_counters": len(matches), "combined_covered": len(covered),
            "pending": len(expected - covered), "expected_jobs": len(expected), "ranked": by_order,
            "transferred_without_native_receipts": sorted(set(inherited) - outcomes.keys()),
            "pending_ids": sorted(expected - covered)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--extra", type=Path, action="append", default=[],
                        help="directory of additional closed ranks from the Cedar or Mac worker")
    args = parser.parse_args()
    result = combine(args.previous, args.checkpoint, args.extra)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if not isinstance(v, list)}))
