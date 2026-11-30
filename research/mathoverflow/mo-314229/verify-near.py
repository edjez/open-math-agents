from pathlib import Path
import json
for f in ['near26.json','near30.json']:
 d=json.loads((Path(__file__).parent/f).read_text())
 labels=set()
 for board in d['squares']:
  s=board['side']; cells=set()
  for k,x,y,w,h in board['tiles']:
   assert 1<=k<=d['N'] and k not in labels and sorted([w,h])==[k,k+1]
   labels.add(k)
   for i in range(x,x+w):
    for j in range(y,y+h):
     assert 0<=i<s and 0<=j<s and (i,j) not in cells
     cells.add((i,j))
  assert len(cells)==s*s
 assert sorted(set(range(1,d['N']+1))-labels)==d['missing']
 print(f,[b['side'] for b in d['squares']],len(labels),'used, missing',d['missing'])
