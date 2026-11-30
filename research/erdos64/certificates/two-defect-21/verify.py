"""Verify the source manifest and build the two-defect research certificate in Lean."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
from pathlib import Path
import re
import subprocess
import time


def dependencies(path):
    result = []
    with path.open() as stream:
        for line in stream:
            if line.startswith('import '):
                result.extend(line.split()[1:])
            elif line.strip() and not line.lstrip().startswith(('/-', '--')):
                break
    return result


def verify(root, project, objects, jobs, lake, lean, target):
    manifest = root / 'SHA256SUMS'
    for line in manifest.read_text().splitlines():
        expected, name = line.split('  ', 1)
        actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
        if expected != actual:
            raise RuntimeError('Source digest mismatch in ' + name)
    src = root / 'lean'
    modules = {}
    graph = {}
    def collect(name):
        if name in graph:
            return
        path = src.joinpath(*name.split('.')).with_suffix('.lean')
        if not path.is_file():
            raise ValueError('Missing certificate source ' + name)
        modules[name] = path
        graph[name] = {dep for dep in dependencies(path)
                       if src.joinpath(*dep.split('.')).with_suffix('.lean').is_file()}
        for dep in graph[name]:
            collect(dep)
    collect(target)
    logs = objects / 'logs'
    logs.mkdir(parents=True, exist_ok=True)
    def artifact(name):
        return objects.joinpath(*name.split('.')).with_suffix('.olean')
    def run(name):
        source, result = modules[name], artifact(name)
        result.parent.mkdir(parents=True, exist_ok=True)
        newer = [source.stat().st_mtime] + [artifact(dep).stat().st_mtime for dep in graph[name]]
        if result.exists() and result.stat().st_mtime >= max(newer):
            return name, 0, 0
        with (logs / (name + '.log')).open('w') as output:
            args = [lake, 'env', 'sh', '-c',
                    'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"',
                    '_', str(objects), lean, '-R', str(src), '-o', str(result), str(source)]
            started = time.monotonic()
            code = subprocess.run(args, cwd=project, stdout=output, stderr=subprocess.STDOUT).returncode
        return name, code, round(time.monotonic() - started, 1)
    def priority(name):
        dist = re.search(r'TwoDefectD(\d+)', name)
        return (0, 0, name) if dist is None else (1, -int(dist[1]), name)
    done, pending, running = set(), set(modules), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for name in sorted(pending, key=priority):
                if len(running) == jobs:
                    break
                if graph[name] <= done:
                    running[pool.submit(run, name)] = name
                    pending.remove(name)
            if not running:
                raise RuntimeError('Cyclic certificate module dependencies')
            complete, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in complete:
                name, code, elapsed = future.result()
                del running[future]
                if code:
                    raise RuntimeError(str(logs / (name + '.log')))
                done.add(name)
                if elapsed:
                    print(name, elapsed, flush=True)
    for name in ('Erdos64TwoDefectResult', 'Erdos64TwoDefectApex'):
        report = logs / (name + '.log')
        if name in done and report.exists():
            print(report.read_text(), end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', required=True, type=Path, help='matching Lake project with Mathlib')
    parser.add_argument('--objects', required=True, type=Path, help='directory for compiled objects and logs')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--theorem', choices=['Erdos64TwoDefectResult', 'Erdos64TwoDefectApex'],
                        default='Erdos64TwoDefectApex')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    verify(Path(__file__).resolve().parent, args.project.resolve(), args.objects.resolve(),
           args.jobs, args.lake, args.lean, args.theorem)
