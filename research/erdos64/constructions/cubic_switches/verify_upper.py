"""Verify the specific switch from rank 276 directly against the 370-vertex witness."""
from pathlib import Path
import sys

from certify import decode_graph6

LIB=Path(__file__).resolve().parents[1]/"cubic_bases_30"
sys.path.insert(0,str(LIB))
from tutte_370 import tutte_coxeter, verify

image=[0,19,25,21,11,22,13,24,14,18,16,6,7,28,17,4,5,27,15,29,9,20,1,12,3,8,26,23,2,10]


def main():
    record=(LIB/"cubic-generators/g7-30.g6").read_text().splitlines()[276]
    g=list(map(set,decode_graph6(record)))
    for a,b in ((20,25),(26,27)):
        g[a].remove(b)
        g[b].remove(a)
    for a,b in ((20,26),(25,27)):
        assert b not in g[a] and a not in g[b]
        g[a].add(b)
        g[b].add(a)
    h=tutte_coxeter()
    assert sorted(image)==list(range(30))
    assert all({image[w] for w in g[v]}==set(h[image[v]]) for v in range(30))
    print("Rank 276 switch (20-25,26-27) -> (20-26,25-27) is isomorphic to the explicit witness base.")
    verify()


if __name__=="__main__":main()
