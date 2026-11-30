"""Audit rank coverage and replay selected result intervals without trusting Cedar's totals."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import io,json,subprocess,sys,tarfile,tempfile
here=Path(__file__).resolve().parent
def digest(data):return sha256(data).hexdigest()
def table(text):
    return [tuple(map(int,line.split())) for line in text.splitlines()[1:]]
def main(path,replay):
    with tarfile.open(path) as ar:
        names=ar.getnames();assert len(set(names))==len(names)
        raw=lambda n:ar.extractfile(n).read()
        read=lambda n:json.loads(raw(n))
        m=read('complete.json');b=read('build.json')
        assert m['source']==b['source'] and m['target']==51 and m['rankcount']==130535
        with tarfile.open(fileobj=io.BytesIO(raw('source.tar.gz'))) as src:
            assert digest(src.extractfile('search.cpp').read())==b['source']==digest((here/'search.cpp').read_bytes())
        cases=sorted([name for name in names if name.startswith('rank-')]);assert len(cases)==m['chunks']==4080
        totals=Counter();frontier=0
        for idx,name in enumerate(cases):
            v=read(name)
            assert v['start']==frontier and name==f'rank-{frontier:06d}.json'
            assert v['stop']==min(frontier+32,130535)
            for k in ['source','binary','compiler']:assert v[k]==b[k]
            assert v['witnesses']==0 and v['stdout'].splitlines()[0].startswith('ranks 130535 target hits 0 ')
            rows=table(v['stdout']);assert rows[13][0]==13 and rows[13][1]==v['stop']-frontier
            assert all(0<=keep<=cnt and clipped==0 and level<51 for level,cnt,keep,clipped in rows)
            for level,cnt,keep,_ in rows:
                if level>=13 or idx==0:totals[level]+=cnt
            if replay and idx in [0,511,1777,3251,4079]:
                cmd=[here/'search','7','51','13',str(frontier),'51',str(v['stop'])]
                test=subprocess.check_output(cmd,text=True)
                assert test==v['stdout'],(idx,test)
            frontier=v['stop']
        assert frontier==130535
        print('complete',len(cases),'intervals',frontier,'ranks',sum(totals.values()),'states, deepest',max(totals),'distribution',dict(sorted(totals.items())))
if __name__=='__main__':main(Path(sys.argv[1]),True)
