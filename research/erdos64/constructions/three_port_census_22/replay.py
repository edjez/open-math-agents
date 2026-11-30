"""Fetch or reuse the published graph6 records, check hashes, and replay the census."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from shutil import copyfileobj

HERE = Path(__file__).resolve().parent


def replay(directory, download):
    manifest = json.loads((HERE / 'inputs.json').read_text())
    expected = (HERE / 'census.log').read_text().splitlines()
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'verify'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                        str(HERE / 'verify.cpp'), '-o', str(binary)], check=True)
        for name, item in manifest.items():
            url = item['url']
            path = directory / url.rsplit('/', 1)[-1]
            if not path.is_file() and download:
                directory.mkdir(parents=True, exist_ok=True)
                with urlopen(url) as response, path.with_suffix('.part').open('wb') as out:
                    copyfileobj(response, out)
                path.with_suffix('.part').replace(path)
            order = int(name[3:5])
            digest = hashlib.sha256()
            opener = gzip.open if path.suffix == '.gz' else open
            report = Path(tmp) / f'{order}.log'
            with opener(path, 'rb') as source, report.open('wb') as out, subprocess.Popen(
                [str(binary), str(order)], stdin=subprocess.PIPE, stdout=out
            ) as child:
                for block in iter(lambda: source.read(1024 * 1024), b''):
                    digest.update(block)
                    child.stdin.write(block)
                child.stdin.close()
                if child.wait():
                    raise RuntimeError(f'verifier failed on {name}')
            actual = report.read_text().splitlines()
            if digest.hexdigest() != item['sha256']:
                raise ValueError(f'uncompressed SHA-256 mismatch for {name}')
            if actual != [line for line in expected if int(line.split()[1]) == order]:
                raise ValueError(f'root or total mismatch at order {order}')
            if int(actual[-1].split()[2]) != item['parents']:
                raise ValueError(f'parent count mismatch at order {order}')
            print(actual[-1], flush=True)
    subprocess.run([sys.executable, str(HERE / 'verify_roots.py')], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, default=HERE / 'inputs')
    parser.add_argument('--download', action='store_true', help='download missing input files')
    options = parser.parse_args()
    replay(options.inputs, options.download)
