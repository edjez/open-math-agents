"""Enumerate canonical FIRST APPEARANCE prefixes, including only induced paths."""
import argparse
def prefixes(dim,depth):
    def walk(path,used):
        if len(path)==depth+1:
            yield path;return
        for direction in range(min(dim,used+1)):
            w=path[-1]^(1<<direction)
            if w in path or any((w^v)&((w^v)-1)==0 for v in path[:-1]):continue
            yield from walk(path+[w],max(used,direction+1))
    yield from walk([0],0)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('dim',type=int);p.add_argument('depth',type=int);a=p.parse_args()
    for i,p in enumerate(prefixes(a.dim,a.depth)):print(i,','.join(map(str,p)))
