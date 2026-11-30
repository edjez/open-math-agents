"""Reconcile one Cedar census archive with its independent rank listing."""

import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory


def audit(path):
    with tarfile.open(path) as archive, TemporaryDirectory() as tmp:
        names = archive.getnames()
        assert len(set(names)) == len(names)
        def raw(name):
            return archive.extractfile(name).read()
        def record(name):
            return json.loads(raw(name))
        manifest = record('complete.json')
        build = record('build.json')
        cap = manifest['cap']
        assert build['cap'] == cap and 8 <= cap <= 48
        assert manifest['verified_path_orders'] == list(range(1, cap+1))
        rank = Path(tmp) / 'rank'
        with tarfile.open(fileobj=io.BytesIO(raw('source.tar.gz'))) as src:
            for name in ('rank.cpp', 'verify_marked_paths.cpp', 'verify_min_degree_paths.cpp'):
                code = src.extractfile('cedar-ranked/' + name).read()
                assert hashlib.sha256(code).hexdigest() == build['sources'][name]
                (Path(tmp) / name).write_bytes(code)
        subprocess.run(['c++', '-std=c++17', '-O2', str(Path(tmp)/'rank.cpp'), '-o', str(rank)], check=True)
        seen_cases = set()
        totals = {'pairs': 0, 'calls': 0}
        def check_case(name, n, i, binary):
            row = record(name)
            assert name not in seen_cases
            seen_cases.add(name)
            assert (row['n'], row['i'], row['cap'], row['exit'], row['binary']) == (n, i, cap, 0, binary)
            return row['output']
        for n in range(1, cap+1):
            if n <= cap-6:
                line = check_case(f'case-{n:02d}.json', n, None, build['serial_sha256'])
                match = re.match(r'path (\d+), ambient (\d+): ruled out, pairs (\d+), calls (\d+),', line)
                assert match and tuple(map(int, match.groups()[:2])) == (n, cap)
                pairs, calls = map(int, match.groups()[2:])
            else:
                listing = subprocess.check_output([str(rank), str(cap), str(n), 'list'], text=True)
                ranks = [list(map(int, row.split())) for row in listing.splitlines()]
                assert ranks == record(f'ranks-{n}.json')
                pairs = len(ranks)
                assert pairs == manifest['rank_counts'][str(n)]
                assert len({mask for _, _, mask in ranks}) == pairs
                sums = [0]*7
                for i, (idx, _, mask) in enumerate(ranks):
                    assert idx == i
                    output = check_case(f'case-{n:02d}-rank-{i:03d}.json', n, i, build['rank_sha256'])
                    verdict, *fields = output.split()
                    numbers = list(map(int, fields))
                    assert verdict == 'closed' and len(numbers) == 12 and numbers[:5] == [cap,n,i,pairs,mask]
                    sums = [a+b for a,b in zip(sums, numbers[5:])]
                assert sums == manifest['rank_totals'][str(n)]
                calls = sums[0]
            totals['pairs'] += pairs
            totals['calls'] += calls
        assert seen_cases == {n for n in names if n.startswith('case-')}
        assert len(seen_cases) == manifest['completed_workers']
        return dict(cap=cap, path_orders=cap, workers=len(seen_cases), **totals,
                    sha256=hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(audit(Path(sys.argv[1])), indent=2))
