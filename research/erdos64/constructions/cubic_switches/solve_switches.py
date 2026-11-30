"""Run the exact existing single-worker CP-SAT cycle-window solver on new 2-switch classes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent


def solve(index, library, out, classes):
    import networkx as nx
    import ortools
    import runpy
    entry = classes[index]
    g = nx.from_graph6_bytes(entry["graph6"].encode("ascii"))
    adjacency = [sorted(g[v]) for v in range(len(g))]
    code = runpy.run_path(str(library/"short-cycle-cells.py"))
    # search writes witnesses relative to its data directory.
    code["search"].__globals__["data"] = out
    print("versions", nx.__version__, ortools.__version__, flush=True)
    code["search"](adjacency, f"switch-{index:03}", 369, "all-shortcut")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library",type=Path,default=ROOT.parent/"cubic_bases_30")
    parser.add_argument("--out",type=Path,default=ROOT/"receipts")
    parser.add_argument("--workers",type=int,default=10)
    parser.add_argument("--index",type=int)
    args=parser.parse_args()
    classes=json.loads((ROOT/"classes.json").read_bytes())["classes"]
    out=args.out.resolve()
    library=args.library.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if args.index is not None:
        solve(args.index,library,out,classes)
        return
    hashes={f:sha256((library/f).read_bytes()).hexdigest() for f in
            ("f5-base.py","f5-library.py","short-cycle-cells.py")}
    def run(entry):
        i=entry["index"]
        receipt=out/f"{i:03}.json"
        source={"cap":369,"graph6":entry["graph6"],"solver_files":hashes}
        if receipt.exists():
            assert json.loads(receipt.read_bytes())["source"]==source
            return
        cmd=[sys.executable,__file__,"--library",str(library),"--out",str(out),"--index",str(i)]
        started=time.monotonic()
        with (out/f"{i:03}.log").open("w") as log:
            p=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
        lines=(out/f"{i:03}.log").read_text().splitlines()
        assert p.returncode==0 and ' INFEASIBLE ' in lines[-1], (i,p.returncode,lines[-4:])
        hits=sorted(p.name for p in out.glob(f"switch-{i:03}-*-witness.json"))
        data=dict(index=i,source=source,outcome="witness" if hits else "excluded",witnesses=hits,
                  seconds=round(time.monotonic()-started,3),log=lines)
        receipt.write_text(json.dumps(data,separators=(",",":"))+"\n")
        assert json.loads(receipt.read_bytes())==data
        print(i,data["outcome"],data["seconds"],flush=True)
    new=[c for c in classes if c["original_rank"] is None]
    with ThreadPoolExecutor(args.workers) as pool:
        list(pool.map(run,new))


if __name__=="__main__":
    main()
