"""Audit catalogue, native receipts and any binary LRAT certificates in the release."""
import argparse
from collections import Counter
from hashlib import sha256
import lzma
import json
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from certify import decode_graph6, encode, graph_cycles

ROOT=Path(__file__).resolve().parent
LIB=ROOT.parent/"cubic_bases_30"


def native(classes):
    inputs={f:sha256((LIB/f).read_bytes()).hexdigest() for f in ("f5-base.py","f5-library.py","short-cycle-cells.py")}
    expected={c["index"] for c in classes if c["original_rank"] is None}
    seen=set()
    solves=Counter()
    with tarfile.open(ROOT/"receipts.tar.gz") as archive:
        for member in archive:
            row=json.load(archive.extractfile(member))
            i=row["index"]
            assert i in expected and i not in seen and member.name==f"receipts/{i:03}.json"
            seen.add(i)
            c=classes[i]
            assert row["source"]=={"cap":369,"graph6":c["graph6"],"solver_files":inputs}
            assert row["outcome"]=="excluded" and row["witnesses"]==[]
            lines=row["log"]
            prefix=f"switch-{i:03}"
            counts=Counter(map(len,graph_cycles(decode_graph6(c["graph6"]),10)))
            assert c["girth"]==min(counts)
            assert c["cycles_through_8"]=={str(k):v for k,v in counts.items() if k<=8}
            assert lines[0]=="versions 3.7 9.15.6755"
            assert lines[1]==f"{prefix} solving {sum(counts.values())} base cycles, cap 369"
            assert lines[-1].startswith(prefix+" INFEASIBLE branches ")
            assert all("WITNESS" not in line for line in lines)
            if len(lines)==6:
                assert lines[2].startswith(prefix+" OPTIMAL branches ")
                _,_,total,_,bad,_,_=lines[3].split()
                assert 0<int(bad)<=int(total)
                assert lines[4]==f"{prefix} solving {sum(counts.values())+min(150,int(bad))} base cycles, cap 369"
            else:
                assert len(lines)==3
            solves[len(lines)//3]+=1
    assert seen==expected
    print(f"{len(seen)} native receipts match the canonical graph, source hashes and cycle counts; models per class {dict(sorted(solves.items()))}.")


def traces(classes, folder, checker):
    manifest=json.loads((folder/"manifest.json").read_bytes())
    rows={r["index"]:r for r in manifest["proofs"]}
    inherited={int(i):v for i,v in manifest["inherited"].items()}
    known={c["index"]:c["original_rank"] for c in classes if c["original_rank"] is not None}
    assert inherited=={i:rank for i,rank in known.items() if i not in rows}
    assert len(rows)>=101
    assert set(rows)==set(range(len(classes)))-set(inherited)
    tally=Counter()
    seen=set()
    with TemporaryDirectory() as d:
        cnf=Path(d)/"case.cnf"
        lrat=Path(d)/"proof.lrat"
        for part in manifest["shards"]:
            shard=folder/part["name"]
            assert sha256(shard.read_bytes()).hexdigest()==part["sha256"]
            with tarfile.open(shard) as archive:
                for member in archive:
                    i=int(member.name.split(".")[0])
                    assert i not in seen and member.name==f"{i:03}.lrat.xz"
                    seen.add(i)
                    row=rows[i]
                    assert row["outcome"]=="UNSAT" and row["base"]==classes[i]["graph6"]
                    assert row["cap"] in (None,369)
                    compressed=archive.extractfile(member).read()
                    assert len(compressed)==row["proof_bytes"]
                    assert sha256(compressed).hexdigest()==row["proof_sha256"]
                    if checker:
                        encode(row["base"],row["limit"],row["cap"],row.get("dual")).write(cnf)
                        assert sha256(cnf.read_bytes()).hexdigest()==row["cnf_sha256"]
                        lrat.write_bytes(lzma.decompress(compressed))
                        checked=subprocess.check_output([checker,cnf,lrat],text=True).strip()
                        assert checked==row["verified"]
                    tally[row["cap"]]+=1
                print(part["name"],"checked",flush=True)
    assert seen==set(rows)
    verb="replayed" if checker else "identified by SHA-256"
    print(f"{len(rows)} binary LRAT refutations {verb}; {tally[None]} unlimited, {tally[369]} capped.")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--labelg",help="nauty 2.8.9 labelg executable for independent recanonicalization")
    p.add_argument("--checker",help="compiled cubic_bases_30/lrat_rup.cpp")
    p.add_argument("--proofs",type=Path,default=ROOT/"certificates")
    opts=p.parse_args()
    catalogue=ROOT/"classes.json"
    cls=json.loads(catalogue.read_bytes())["classes"]
    assert [c["index"] for c in cls]==list(range(106))
    assert [c["graph6"] for c in cls]==sorted({c["graph6"] for c in cls})
    assert sorted(c["original_rank"] for c in cls if c["original_rank"] is not None)==[118,273,276,280,350]
    if opts.labelg:
        from enumerate_switches import census
        with TemporaryDirectory() as directory:
            fresh=Path(directory)/"classes.json"
            census(LIB/"cubic-generators/g7-30.g6",opts.labelg,fresh)
            assert json.loads(fresh.read_bytes())==json.loads(catalogue.read_bytes())
    native(cls)
    traces(cls,opts.proofs,opts.checker)


if __name__=="__main__":main()
