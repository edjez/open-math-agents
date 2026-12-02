#!/usr/bin/env python3
"""Replay sparse-projection certificates in restartable Lean modules."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from generate import replace_if_changed, write_modules


SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parents[2]
TOOLCHAIN = ROOT / 'toolchain'
LEAN = TOOLCHAIN / 'lean-4.33.1-darwin_aarch64' / 'bin' / 'lean'
FORMAL_CONJECTURES = TOOLCHAIN / 'formal-conjectures'
PROOFS = SOURCE.parent

COMMON_MODULES = [
    'Erdos64Sparse', 'Erdos64SparseCertificate', 'Erdos64SparseBound',
    'Erdos64SparseTable', 'Erdos64SparsePackedRoutes', 'Erdos64SparseFast',
]


def compile_module(module, destination, env, lean):
    source = destination / f'{module}.lean'
    output = destination / f'{module}.olean'
    dependencies = [
        destination / f'{name}.olean'
        for name in re.findall(r'^import (\w+)$', source.read_text(), re.M)
        if (destination / f'{name}.lean').is_file()
    ]
    newest_input = max(path.stat().st_mtime_ns for path in [source, lean, *dependencies])
    if output.is_file() and output.stat().st_mtime_ns >= newest_input:
        return
    pending = destination / f'{module}.olean.pending.{os.getpid()}'
    log = destination / f'{module}.log'
    with log.open('w') as stream:
        checked = subprocess.run(
            [str(lean), '-R', str(destination), '-o', str(pending), source.name],
            cwd=destination, env=env, stdout=stream, stderr=subprocess.STDOUT,
        )
    if checked.returncode or not pending.is_file():
        raise RuntimeError(f'{module} failed. See {log}')
    pending.replace(output)
    print(f'checked {module}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('deficit', type=int, choices=[7, 8])
    parser.add_argument('--build', type=Path, default=SOURCE / '.build')
    parser.add_argument('--proofs', type=Path, default=PROOFS)
    parser.add_argument('--lean', help='Lean executable. Defaults to the pinned local binary or Lean on PATH.')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--block-size', type=int, default=4)
    parser.add_argument('--batch-size', type=int, default=4)
    parser.add_argument('--from-order', type=int, default=1)
    parser.add_argument('--through-order', type=int)
    args = parser.parse_args()
    target = args.build.resolve()
    target.mkdir(parents=True, exist_ok=True)
    name = {7: 'Seven', 8: 'Eight'}[args.deficit]
    stop = {7: 14, 8: 16}[args.deficit]
    last = args.through_order or stop - 1
    if not 1 <= args.from_order <= last < stop:
        parser.error(f'choose a valid order interval from 1 through {stop-1}')
    if min(args.jobs, args.block_size, args.batch_size) < 1:
        parser.error('jobs, block size, and batch size must be positive')

    selected = args.lean or (str(LEAN) if LEAN.is_file() else 'lean')
    executable = shutil.which(selected)
    if executable is None:
        parser.error(f'Lean executable not found: {selected}')
    lean = Path(executable).resolve()
    libs = [str(target)]
    if os.environ.get('LEAN_PATH'):
        libs.append(os.environ['LEAN_PATH'])
    elif (FORMAL_CONJECTURES / '.lake/packages').is_dir():
        libs.append(str(FORMAL_CONJECTURES / '.lake/build/lib/lean'))
        libs.extend(str(pkg / '.lake/build/lib/lean')
                    for pkg in (FORMAL_CONJECTURES / '.lake/packages').iterdir())
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(libs)}
    write_modules(args.deficit, target, SOURCE / f'deficit{args.deficit}.txt.gz',
                  args.block_size, args.batch_size)

    def check(module):
        compile_module(module, target, env, lean)

    def check_support(module):
        local = SOURCE / f'{module}.lean'
        raw = local if local.exists() else args.proofs / f'{module}.lean'
        replace_if_changed(target / raw.name, raw.read_text())
        check(module)

    for module in COMMON_MODULES:
        check_support(module)

    blocks = list(map(int, (target / f'{name}.levels').read_text().split()))
    prefix = f'Erdos64Sparse{name}'
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for _ in pool.map(check, (f'{prefix}Data{n}' for n in range(args.from_order, last + 2))):
            pass
        for order in range(args.from_order, last + 1):
            batch_count = (blocks[order - 1] + args.batch_size - 1) // args.batch_size
            for _ in pool.map(check, (f'{prefix}Check{order}_{i}' for i in range(batch_count))):
                pass
            check(f'{prefix}Level{order}')
    if args.from_order != 1 or last != stop - 1:
        return
    check(f'{prefix}Certificate')
    seven = (target / 'Erdos64SparseSevenCertificate.olean').is_file()
    eight = (target / 'Erdos64SparseEightCertificate.olean').is_file()
    if seven:
        for module in [
            'Erdos64SparseSixCertificate', 'Erdos64SparseSix', 'Erdos64SparseProfile',
            'Erdos64Parity', 'Erdos64HighTriples', 'Erdos64TriplePacking',
            'Erdos64PackedProjection', 'Erdos64HighVertices', 'Erdos64HighDensity',
            'Erdos64HighDispersion', 'Erdos64SparseSevenBound',
        ]:
            check_support(module)
    if seven and eight:
        check_support('Erdos64SparseReplayBound')
        check_support('Erdos64SparseReplayVerified')


if __name__ == '__main__':
    try:
        main()
    except RuntimeError as error:
        sys.exit(str(error))
