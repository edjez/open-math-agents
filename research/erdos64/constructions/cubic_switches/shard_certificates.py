"""Distribute the compact LRATs in four switch shards and a supplemental census shard."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tarfile


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packed",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    classes=json.loads(Path(__file__).with_name("classes.json").read_bytes())["classes"]
    rows=sorted((json.loads(p.read_bytes()) for p in args.packed.glob("*.json")),key=lambda r:r["index"])
    fresh={c["index"] for c in classes if c["original_rank"] is None}
    assert {r["index"] for r in rows}==set(range(len(classes)))-{1,66}
    args.output.mkdir(parents=True,exist_ok=True)
    groups=[(f"proofs-{a:03}-{b:03}.tar",fresh & set(range(a,b+1)))
            for a,b in ((0,26),(27,52),(53,78),(79,105))]
    groups.append(("proofs-legacy.tar",{34,46,49}))
    shards=[]
    for name,indices in groups:
        dst=args.output/name
        with tarfile.open(dst,"w",format=tarfile.USTAR_FORMAT) as output:
            for row in rows:
                i=row["index"]
                if i not in indices:continue
                proof=args.packed/f"{i:03}.lrat.xz"
                assert sha256(proof.read_bytes()).hexdigest()==row["proof_sha256"]
                member=tarfile.TarInfo(proof.name)
                member.size=proof.stat().st_size
                member.mode=0o644
                with proof.open("rb") as stream:output.addfile(member,stream)
        shards.append(dict(name=name,sha256=sha256(dst.read_bytes()).hexdigest(),bytes=dst.stat().st_size))
    manifest=dict(inherited={"1":280,"66":276},proofs=rows,shards=shards)
    (args.output/"manifest.json").write_text(json.dumps(manifest,separators=(",",":"))+"\n")


if __name__=="__main__":main()
