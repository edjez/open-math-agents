"""Choose the strongest checked trace per class, dependency-trim it, and recheck it."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from hashlib import sha256
import gzip
import json
import lzma
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from certify import encode


def pack_one(path,dest,trimmer,checker):
    row=json.loads(path.read_bytes())
    i=row["index"]
    manifest=dest/f"{i:03}.json"
    if manifest.is_file():
        old=json.loads(manifest.read_bytes())
        if (old["cap"],old["limit"])==(row["cap"],row["limit"]):
            return old
    with TemporaryDirectory() as d:
        d=Path(d)
        old=path.with_suffix(".lrat.gz")
        assert sha256(old.read_bytes()).hexdigest()==row["proof_sha256"]
        with gzip.open(old,"rb") as src,(d/"old").open("wb") as out:
            shutil.copyfileobj(src,out)
        subprocess.run([trimmer,d/"old",d/"new"],check=True)
        encode(row["base"],row["limit"],row["cap"],row.get("dual")).write(d/"in.cnf")
        assert sha256((d/"in.cnf").read_bytes()).hexdigest()==row["cnf_sha256"]
        row["verified"]=subprocess.check_output([checker,d/"in.cnf",d/"new"],text=True).strip()
        packed=dest/f"{i:03}.lrat.xz"
        with (d/"new").open("rb") as src,lzma.open(packed,"wb",preset=1) as out:
            shutil.copyfileobj(src,out)
        row["proof_sha256"]=sha256(packed.read_bytes()).hexdigest()
        row["proof_bytes"]=packed.stat().st_size
        del row["seconds"]
        manifest.write_text(json.dumps(row,separators=(",",":"))+"\n")
        print(i,row["limit"],row["cap"],row["proof_bytes"],flush=True)
        return row


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("dest",type=Path)
    p.add_argument("trimmer",type=Path)
    p.add_argument("checker",type=Path)
    p.add_argument("--workers",type=int,default=4)
    a=p.parse_args()
    a.dest.mkdir(parents=True,exist_ok=True)
    chosen={}
    for path in sorted(a.source.glob("*.json")):
        row=json.loads(path.read_bytes())
        if row["outcome"]!="UNSAT": continue
        key=(row["cap"] is not None,row["limit"])
        i=row["index"]
        if i not in chosen or key<chosen[i][0]:
            chosen[i]=(key,path)
    worker=partial(pack_one,dest=a.dest,trimmer=a.trimmer.resolve(),checker=a.checker.resolve())
    with ProcessPoolExecutor(a.workers) as pool:
        list(pool.map(worker,[chosen[i][1] for i in sorted(chosen)]))


if __name__=="__main__":main()
