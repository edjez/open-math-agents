#!/usr/bin/env python3
"""Seal, independently audit, or restore an order-49 census checkpoint."""

import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

CAP = 49
SERIAL = range(1, 44)
RANKED = range(44, 50)
CASE = re.compile(r"case-(\d{2})(?:-rank-(\d{3}))?\.json")
FAILURE = re.compile(r"failure-\d+-(?:\d+|None)-\d+\.json")
BUILT = ("rank.cpp", "verify_marked_paths.cpp", "verify_min_degree_paths.cpp")
METADATA = {"build.json", *(f"ranks-{n}.json" for n in RANKED)}
COUNTERS = ("pairs", "calls", "expanded", "memo", "rebases", "stored",
            "residual roots", "residual states", "longer-path prunes", "excess prunes")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(content):
    return hashlib.sha256(content).hexdigest()


def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def case_name(n, i=None):
    return f"case-{n:02d}.json" if i is None else f"case-{n:02d}-rank-{i:03d}.json"


def receipt_names(directory):
    return {p.name for p in directory.iterdir()
            if CASE.fullmatch(p.name) or FAILURE.fullmatch(p.name)
            or p.name in METADATA or p.name == "complete.json"}


def process_sample(scratch):
    running = {}
    if not Path("/proc").is_dir():
        return running
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            args = (entry / "cmdline").read_bytes().decode().rstrip("\0").split("\0")
        except (OSError, UnicodeDecodeError):
            continue
        if len(args) == 4 and args[:2] == [str(scratch / "rank"), str(CAP)]:
            if args[2].isdigit() and args[3].isdigit():
                running[case_name(int(args[2]), int(args[3]))] = int(entry.name)
        elif len(args) == 5 and args[:4] == [
                str(scratch / "serial"), "--also-32", "--ambient", str(CAP)]:
            if args[4].isdigit():
                running[case_name(int(args[4]))] = int(entry.name)
    return running


def common_cut(scratch, output, attempts=40):
    for _ in range(attempts):
        first = receipt_names(scratch)
        if METADATA.issubset(first) and first == receipt_names(output):
            running = process_sample(scratch)
            if first == receipt_names(scratch) == receipt_names(output):
                when = datetime.now(timezone.utc)
                # Committed files are immutable, so new jobs can finish during readback.
                payload = {name: (scratch / name).read_bytes() for name in first}
                for name in first:
                    require(payload[name] == (output / name).read_bytes(),
                            f"receipt bytes disagree: {name}")
                return payload, running, when
        time.sleep(0.25)
    raise RuntimeError("failed to obtain a stable common receipt inventory")


def read_tar(stream):
    result = {}
    with tarfile.open(fileobj=stream, mode="r:*") as archive:
        for member in archive:
            name = PurePosixPath(member.name)
            require(not name.is_absolute() and ".." not in name.parts, f"unsafe member: {name}")
            if member.isdir():
                continue
            require(member.isfile() and str(name) not in result, f"invalid member: {name}")
            result[str(name)] = archive.extractfile(member).read()
    return result


def check_case(name, receipt, build, rows):
    fields = CASE.fullmatch(name)
    n = int(fields[1])
    i = int(fields[2]) if fields[2] is not None else None
    kind = "serial" if i is None else "rank"
    require((receipt["cap"], receipt["n"], receipt["i"], receipt["exit"], receipt["binary"])
            == (CAP, n, i, 0, build[f"{kind}_sha256"]), f"receipt identity: {name}")
    require(isinstance(receipt["stderr"], str) and isinstance(receipt["seconds"], (int, float))
            and math.isfinite(receipt["seconds"]) and receipt["seconds"] >= 0,
            f"invalid runtime fields: {name}")
    output = receipt["output"]
    if i is None:
        prefix = f"path {n}, ambient {CAP}: ruled out, "
        require(output.startswith(prefix), f"serial verdict: {name}")
        parts = output[len(prefix):].split(", ")
        require(len(parts) == len(COUNTERS), f"serial counters: {name}")
        counters = []
        for part, label in zip(parts, COUNTERS):
            match = re.fullmatch(re.escape(label) + r" (\d+)", part)
            require(match is not None, f"invalid serial counter {label}: {name}")
            counters.append(int(match[1]))
        return counters[0], counters[1]
    outcome, *values = output.split()
    require(outcome == "closed" and len(values) == 12 and
            all(re.fullmatch(r"\d+", value) for value in values), f"rank verdict: {name}")
    numbers = list(map(int, values))
    require(numbers[:5] == [CAP, n, i, len(rows[n]), rows[n][i][2]], f"rank identity: {name}")
    return 1, numbers[5]


def inspect(payload, rank_binary):
    build = json.loads(payload["build.json"])
    require(build["cap"] == CAP, "wrong build cap")
    for kind in ("rank", "serial"):
        require(sha(payload[f"linux/{kind}"]) == build[f"{kind}_sha256"], f"binary mismatch: {kind}")
    source = read_tar(io.BytesIO(payload["source.tar.gz"]))
    for name in BUILT:
        require(sha(source["cedar-ranked/" + name]) == build["sources"][name],
                f"source mismatch: {name}")
    rows = {}
    expected = {case_name(n) for n in SERIAL}
    for n in RANKED:
        listing = subprocess.check_output([str(rank_binary), str(CAP), str(n), "list"], text=True)
        rows[n] = [list(map(int, line.split())) for line in listing.splitlines()]
        require(rows[n] == json.loads(payload[f"ranks-{n}.json"]), f"regenerated rank list {n}")
        require(all(len(row) == 3 and row[0] == i and row[1] >= 0 and row[2] > 0
                    for i, row in enumerate(rows[n])) and
                len({row[2] for row in rows[n]}) == len(rows[n]), f"malformed rank list {n}")
        expected.update(case_name(n, i) for i in range(len(rows[n])))
    checked = {name for name in payload if CASE.fullmatch(name)}
    require(checked <= expected, f"unexpected job IDs: {sorted(checked - expected)}")
    counts = {name: check_case(name, json.loads(payload[name]), build, rows) for name in checked}
    groups = {}
    for n in RANKED:
        known = [i for i in range(len(rows[n])) if case_name(n, i) in checked]
        pending = sorted(set(range(len(rows[n]))) - set(known))
        prefix = pending[0] if pending else len(rows[n])
        groups[str(n)] = {"total": len(rows[n]), "checked_records": len(known),
                          "admitted_prefix": prefix, "pending_ranks": pending}
    serial = [n for n in SERIAL if case_name(n) in checked]
    return {"cap": CAP, "expected_jobs": len(expected), "checked_workers": len(checked),
            "checked_ids": sorted(checked), "pending_ids": sorted(expected - checked),
            "checked_serial_orders": serial, "ranked": groups,
            "fully_closed_path_orders": serial + [int(n) for n, row in groups.items()
                                                  if row["admitted_prefix"] == row["total"]],
            "recorded_pairs": sum(pair for pair, _ in counts.values()),
            "recorded_primary_calls": sum(calls for _, calls in counts.values())}


def command(*args):
    return subprocess.check_output(args, text=True, stderr=subprocess.STDOUT).strip()


def compiler_details(scratch):
    driver = shutil.which("g++") or shutil.which("clang++")
    require(driver is not None, "C++ compiler driver not found")
    programs = {"driver": Path(driver).resolve()}
    for name in ("cc1plus", "as", "ld"):
        path = command(driver, "-print-prog-name=" + name)
        programs[name] = Path(shutil.which(path) or path).resolve()
    return {"compiler_version": command(driver, "--version"), "target": command(driver, "-dumpmachine"),
            "compiler_path": driver, "compiler_options": ["-std=c++17", "-O3"],
            "programs": {name: {"path": str(path), "sha256": sha(path.read_bytes())}
                         for name, path in programs.items()},
            "kernel": command("uname", "-a"),
            "dynamic_links": {kind: command("ldd", str(scratch / kind)) for kind in ("rank", "serial")}}


def checksums(payload):
    return "".join(f"{sha(data)}  {name}\n" for name, data in sorted(payload.items())).encode()


def write_archive(path, payload, when):
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / path.name
        with tarfile.open(target, "w:gz") as archive:
            for name, data in sorted(payload.items()):
                member = tarfile.TarInfo(name)
                member.size = len(data)
                member.mtime = int(when.timestamp())
                member.mode = 0o755 if name.startswith("linux/") else 0o644
                archive.addfile(member, io.BytesIO(data))
        content = target.read_bytes()
    digest = sha(content)
    # Cedar's durable mount does not support renames. The checksum is the commit marker.
    put_once(path, content)
    put_once(path.with_suffix(path.suffix + ".sha256"), f"{digest}  {path.name}\n".encode())
    return digest


def seal(args):
    scratch, output, src = args.scratch.resolve(), args.output.resolve(), args.source.resolve()
    payload, running, when = common_cut(scratch, output)
    payload["source.tar.gz"] = (output / "source.tar.gz").read_bytes()
    require(payload["source.tar.gz"] == (src / "source.tar.gz").read_bytes(),
            "source archive differs from live source volume")
    for name, data in read_tar(io.BytesIO(payload["source.tar.gz"])).items():
        require((src / name).read_bytes() == data, f"live source differs: {name}")
    for kind in ("rank", "serial"):
        payload[f"linux/{kind}"] = (scratch / kind).read_bytes()
    if args.archived_build:
        original = read_checked_archive(args.archived_build)
        for name in ("build.json", "source.tar.gz", "linux/rank", "linux/serial"):
            require(payload[name] == original[name], f"archived build differs: {name}")
        payload["compiler.json"] = original["compiler.json"]
        payload["restart-runtime.json"] = dump({
            "build_archive_sha256": sha(args.archived_build.read_bytes()),
            "kernel": command("uname", "-a"),
            "dynamic_links": {kind: command("ldd", str(scratch / kind))
                              for kind in ("rank", "serial")},
        })
    else:
        payload["compiler.json"] = dump(compiler_details(scratch))
    this = Path(__file__).resolve()
    payload[this.name] = this.read_bytes()
    payload["resume-controller.py"] = this.with_name("resume-controller.py").read_bytes()
    state = inspect(payload, scratch / "rank")
    pending = set(state["pending_ids"])
    state.update({"captured_utc": when.isoformat(),
                  "observed_running": {name: pid for name, pid in running.items() if name in pending},
                  "pending_not_observed_running": sorted(pending - running.keys()),
                  "failed_attempt_files": sorted(name for name in payload if FAILURE.fullmatch(name)),
                  "receipt_boundary": "matching scratch and durable committed filename sets"})
    payload["checkpoint.json"] = dump(state)
    payload["SHA256SUMS"] = checksums(payload)
    suffix = args.label or when.strftime("%Y%m%dT%H%M%S%fZ")
    require(re.fullmatch(r"[a-zA-Z0-9_-]+", suffix) is not None, "invalid archive label")
    path = output / f"resume-{suffix}.tar.gz"
    digest = write_archive(path, payload, when)
    print(json.dumps({"archive": str(path), "sha256": digest,
                      "checked_workers": state["checked_workers"], "expected_jobs": state["expected_jobs"],
                      "observed_running": len(state["observed_running"]),
                      "fully_closed_path_orders": state["fully_closed_path_orders"]}))


def read_checked_archive(path):
    with path.open("rb") as file:
        payload = read_tar(file)
    manifest = payload.pop("SHA256SUMS")
    require(manifest == checksums(payload), "archive member checksums disagree")
    return payload


def audit(args):
    payload = read_checked_archive(args.archive)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        if args.native:
            rank = tmp / "rank"
            rank.write_bytes(payload["linux/rank"])
            rank.chmod(0o755)
        else:
            source = read_tar(io.BytesIO(payload["source.tar.gz"]))
            for name in BUILT:
                (tmp / name).write_bytes(source["cedar-ranked/" + name])
            rank = tmp / "rank"
            subprocess.run(["c++", "-std=c++17", "-O2", str(tmp / "rank.cpp"), "-o", str(rank)],
                           check=True)
        state = inspect(payload, rank)
    declared = json.loads(payload["checkpoint.json"])
    require(all(declared[key] == value for key, value in state.items()), "coverage manifest disagrees")
    pending, running = set(state["pending_ids"]), set(declared["observed_running"])
    missing = set(declared["pending_not_observed_running"])
    require(running.isdisjoint(missing) and running | missing == pending, "pending partition disagrees")
    print(json.dumps({"checked_workers": state["checked_workers"], "expected_jobs": state["expected_jobs"],
                      "pending_workers": len(pending), "observed_running": len(running),
                      "recorded_pairs": state["recorded_pairs"],
                      "recorded_primary_calls": state["recorded_primary_calls"],
                      "ranked": {n: {k: row[k] for k in ("total", "checked_records", "admitted_prefix")}
                                 for n, row in state["ranked"].items()},
                      "sha256": sha(args.archive.read_bytes())}, sort_keys=True))


def put_once(path, content):
    if path.exists():
        require(path.read_bytes() == content, f"refusing to overwrite {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as file:
            file.write(content)
    require(path.read_bytes() == content, f"restore verification failed: {path}")


def restore(args):
    payload = read_checked_archive(args.archive)
    source = read_tar(io.BytesIO(payload["source.tar.gz"]))
    for name, data in source.items():
        put_once(args.source / name, data)
    put_once(args.source / "source.tar.gz", payload["source.tar.gz"])
    put_once(args.source / "cedar-ranked/resume-controller.py", payload["resume-controller.py"])
    for kind in ("rank", "serial"):
        binary = args.source / "linux" / kind
        put_once(binary, payload[f"linux/{kind}"])
        binary.chmod(0o755)
    for name, data in payload.items():
        if CASE.fullmatch(name) or name in METADATA or name == "source.tar.gz":
            put_once(args.output / name, data)
    print(json.dumps({"source": str(args.source), "results": str(args.output),
                      "restored_workers": len([name for name in payload if CASE.fullmatch(name)])}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    make = commands.add_parser("seal")
    make.add_argument("--scratch", type=Path, default=Path("/scratch/erdos64-cap-49"))
    make.add_argument("--output", type=Path, default=Path("/output/erdos64-cap-49"))
    make.add_argument("--source", type=Path, default=Path("/scratch/erdos64-cap49-source"))
    make.add_argument("--archived-build", type=Path,
                      help="checkpoint supplying the byte-identical executables and their compiler record")
    make.add_argument("--label", help="immutable archive suffix; defaults to the UTC timestamp")
    make.set_defaults(run=seal)
    check = commands.add_parser("audit")
    check.add_argument("archive", type=Path)
    check.add_argument("--native", action="store_true", help="use the archived Linux rank binary")
    check.set_defaults(run=audit)
    unpack = commands.add_parser("restore")
    unpack.add_argument("archive", type=Path)
    unpack.add_argument("--source", type=Path, required=True)
    unpack.add_argument("--output", type=Path, required=True)
    unpack.set_defaults(run=restore)
    args = parser.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
