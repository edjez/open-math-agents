"""Enumerate the simple connected 2-switches and canonically identify their bases."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import subprocess
import networkx as nx


def canonical(records, labelg):
    p = subprocess.run([labelg, "-qg"], input=b"\n".join(records)+b"\n", stdout=subprocess.PIPE, check=True)
    lines = p.stdout.splitlines()
    assert len(lines) == len(records)
    return [line.decode("ascii") for line in lines]


def cycles(g, limit):
    neighbors = [sorted(g[i]) for i in range(len(g))]
    for root in range(len(g)):
        def grow(path):
            x = path[-1]
            if len(path) >= 3 and root in neighbors[x] and path[1] < x:
                yield tuple(path)
            if len(path) < limit:
                for y in neighbors[x]:
                    if y > root and y not in path:
                        yield from grow(path+[y])
        yield from grow([root])


def census(source, labelg, output):
    original = source.read_bytes().splitlines()
    old = {r:i for i,r in enumerate(canonical(original, labelg))}
    assert len(old) == len(original) == 546
    labels, records = [], []
    for rank in (276,280):
        g = nx.from_graph6_bytes(original[rank])
        edges = sorted(tuple(sorted(e)) for e in g.edges())
        for (a,b),(c,d) in combinations(edges,2):
            if len({a,b,c,d}) != 4:
                continue
            for x,y in ((c,d),(d,c)):
                if g.has_edge(a,x) or g.has_edge(b,y):
                    continue
                h = g.copy()
                h.remove_edges_from(((a,b),(c,d)))
                h.add_edges_from(((a,x),(b,y)))
                if nx.is_connected(h):
                    records.append(nx.to_graph6_bytes(h,header=False).strip())
                    labels.append((rank,a,b,x,y))
    grouped = defaultdict(list)
    for key, label in zip(canonical(records,labelg),labels):
        grouped[key].append(label)
    classes = []
    for i,(key,operations) in enumerate(sorted(grouped.items())):
        g = nx.from_graph6_bytes(key.encode("ascii"))
        spectrum = Counter(map(len,cycles(g,8)))
        classes.append(dict(index=i, graph6=key, girth=min(spectrum), original_rank=old.get(key),
                            cycles_through_8=dict(sorted(spectrum.items())), operations=operations))
    result = {"source_ranks":[276,280], "canonicalizer":"nauty 2.8.9 labelg -qg","classes":classes}
    output.write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("labelled switches by source",dict(Counter(r[0] for r in labels)))
    for r in (276,280):
        print("distinct classes from",r,sum(any(t[0]==r for t in c["operations"]) for c in classes))
    print("classes",len(classes),"girths",dict(sorted(Counter(c["girth"] for c in classes).items())))
    print("previously covered ranks",[c["original_rank"] for c in classes if c["original_rank"] is not None])


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("labelg")
    parser.add_argument("--source",type=Path,default=Path(__file__).resolve().parents[1]/"cubic_bases_30/cubic-generators/g7-30.g6")
    parser.add_argument("--out",type=Path,default=Path(__file__).with_name("classes.json"))
    a=parser.parse_args()
    census(a.source,a.labelg,a.out)
