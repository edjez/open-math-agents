from pathlib import Path
import json,subprocess
root=Path(__file__).parent
w=json.loads((root/'lower50.json').read_text())
def translate(w):
 used=[];canonical=[0]
 for v,z in zip(w,w[1:]):
  b=v^z;assert b>0 and b&(b-1)==0
  if b not in used:used.append(b)
  canonical.append(canonical[-1]^(1<<used.index(b)))
 return canonical
def prefix_rank(path):
 star=[sum(1<<(v^(1<<i)) for i in range(7)) | (1<<v) for v in range(128)]
 rank=-1
 def explore(d,v,u,ban,matching):
  nonlocal rank
  if d==13:
   rank+=1
   return rank if matching else None
  new=ban|star[v]
  if 128-bin(new).count('1')<50-d-1:return
  for i in range(min(7,u+1)):
   y=v^(1<<i)
   if ban>>y&1:continue
   ans=explore(d+1,y,max(u,i+1),new,matching and path[d+1]==y)
   if ans is not None:return ans
 return explore(0,0,0,0,True)
for path in [w,list(reversed(w))]:
 k=prefix_rank(translate(path));assert k is not None
 line=subprocess.check_output([root/'search','7','50','13',str(k),'50'],text=True).splitlines()[0]
 assert int(line.split()[4])>0
 print(k,line)
