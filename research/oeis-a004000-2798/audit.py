from pathlib import Path
from math import comb
from hashlib import sha256
from datetime import datetime
for i,file in enumerate(['growth.cpp','rays.cpp','loop.cpp','poly.cpp'],1):
 j=Path('job'+str(i)).read_text().strip()
 lines=Path('receipt'+str(i)).read_text().splitlines()
 assert lines[-2]=='EXIT 0' and lines[1].split()==[sha256(Path(file).read_bytes()).hexdigest(),'../'+j+'.cpp']
 elapsed=(datetime.strptime(lines[-1],'%a %b %d %H:%M:%S UTC %Y')-datetime.strptime(lines[0],'%a %b %d %H:%M:%S UTC %Y')).total_seconds()
 data=[l.split() for l in lines[2:-2] if l[0].isdigit()]
 if i==1:assert len(data)==36 and all(comb(int(v[0])+8,8)==int(v[1]) and int(v[5])==0 for v in data)
 if i in (2,3):assert len(data)==(27 if i==2 else 44) and all(9*comb(int(v[0])+7,7)==int(v[1]) and int(v[3])==0 for v in data)
 if i==3:assert all(int(v[4])==0 for v in data)
 if i==4:
  assert len(data)==8
  for v in data:
   n,b,p,c,r,o,g,s=map(int,v[:-1])
   assert c==p*(comb(b+9,9)-comb(b+9-n,9)) and not o and not g and s==r
 print(j,file,elapsed,round(elapsed*.0004,5),sum(int(v[1 if i!=4 else 3]) for v in data))
