"""Regenerate all 381 CNFs and verify the supplied durable receipts and sample archive."""
import argparse, collections, hashlib, json, pathlib, re, subprocess, tarfile, tempfile
from paired import paired
from residual import build

def require(ok, message):
    if not ok: raise ValueError(message)

def digest(path):
    state=hashlib.sha256()
    with path.open('rb') as stream:
        for buf in iter(lambda:stream.read(1048576), b''):state.update(buf)
    return state.hexdigest()

def audit(directory, archives, checker):
    source=directory/'complete-381.json'
    rows=json.loads(source.read_text())
    require([r['id'] for r in rows]==list(range(381)), 'missing or duplicate representative ID')
    manifest=''.join(f"{i} {','.join(map(str,p))} {','.join(map(str,q))}\n" for i,(p,q) in enumerate(paired(7,51,3)))
    require((directory/'paired7.tsv').read_text()==manifest,'regenerated covering manifest differs')
    counts=collections.Counter()
    supplied={}
    for p in archives:
        match=re.fullmatch(r'q7-51-pair(\d{3})\.tar\.gz',p.name)
        require(match is not None,'invalid archive name')
        ix=int(match.group(1));require(0<=ix<len(rows) and ix not in supplied,'invalid or duplicate archive ID')
        supplied[ix]=p
    with tempfile.TemporaryDirectory() as tmp:
        tmp=pathlib.Path(tmp)
        for r,line in zip(rows,manifest.splitlines()):
            i=r['id'];key=f'q7-51-pair{i:03d}'; _,p,q=line.split()
            p,q=([int(x) for x in seq.split(',')] for seq in (p,q))
            require(r['prefix']==p and r['suffix']==q and r['status']=='UNSAT' and r['solver']=='2.1.2',key)
            cnf=tmp/'regenerated.cnf';f,domain=build(7,51,cnf,p,0,q)
            require((len(domain),f.last,len(f.clauses))==(r['reachable'],r['variables'],r['clauses']),key+' dimensions')
            require(digest(cnf)==r['cnf_sha256'],key+' CNF hash')
            for h in ['archive_sha256','proof_sha256']:
                require(re.fullmatch('[a-f0-9]{64}',r[h]),key+' malformed hash')
            m=re.fullmatch(r'binary LRAT checked; input clauses (\d+), RUP steps (\d+), empty clause verified',r['replay'])
            require(m and int(m[1])==r['clauses'] and int(m[2])>0,key+' replay receipt')
            counts['representatives']+=1; counts['RUP_steps']+=int(m[2])
            counts['LRAT_bytes']+=r['lrat_bytes'];counts['archive_bytes']+=r['archive_bytes']
            if i not in supplied:continue
            a=supplied[i]
            require(a.stat().st_size==r['archive_bytes'] and digest(a)==r['archive_sha256'],key+' archive content')
            with tarfile.open(a,'r:gz') as archive:
                for name,h in [('problem.cnf',r['cnf_sha256']),('proof.lrat',r['proof_sha256'])]:
                    dst=tmp/name
                    with archive.extractfile(key+'/'+name) as src,dst.open('wb') as sink:
                        for buf in iter(lambda:src.read(1048576),b''):sink.write(buf)
                    require(digest(dst)==h,key+' '+name)
                require((tmp/'proof.lrat').stat().st_size==r['lrat_bytes'],key+' LRAT length')
            replay=subprocess.check_output([str(checker.resolve()),str(cnf),str(tmp/'proof.lrat')],text=True).strip()
            require(replay==r['replay'],key+' independent replay')
            counts['local_archive_replays']+=1
    print('manifest SHA256',digest(source))
    print(json.dumps(dict(counts),sort_keys=True))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--archive',action='append',type=pathlib.Path,default=[])
    parser.add_argument('--checker',type=pathlib.Path,default=pathlib.Path('./lrat_rup'))
    args=parser.parse_args();audit(pathlib.Path(__file__).resolve().parent,args.archive,args.checker)
