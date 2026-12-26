from itertools import combinations
from pathlib import Path
import subprocess as sp
from fractions import Fraction as F
from math import lcm,gcd,isqrt
exec(Path('join.py').read_text().split('grids={')[0])
pool={tuple(map(int,line.split())) for f in ['grids','fresh'] for line in open(f)}
seen=set()
folder=Path('round')
folder.mkdir(exist_ok=True)
code=Path('curves.py').read_text().replace('b))<5','b))<4')
(folder/'curves.py').write_text(code[:code.index('  for j in range(5):')]+'''  b=raw[4:]
  yield i,0,a,b,[x-b[0] for x in b[1:]]+[0]
'''+code[code.index("if __name__"):])
(folder/'exact.py').write_text(Path('exact.py').read_text().replace("  if square(x+b[-1]):print('SOLVED',i,j,x)",""))
for it in range(10):
 z=cores(pool)
 both=set(z)
 for r in z:both.add(canon(r[4:],r[:4]))
 todo=sorted(both-seen)
 print('iteration',it,'pool',len(pool),'cores',len(both),'remaining',len(todo),flush=True)
 for r in z:
  a,b=r[:4],r[4:]
  op=canon(b,a)
  for u in z[r]:
   for v in z.get(op,[]):
    x=v*F(b[1]-b[0],op[1])-b[0]
    s=x+u
    if s>=0 and isqrt(s.numerator)**2==s.numerator and isqrt(s.denominator)**2==s.denominator:
     print("SOLVED",r,x,u)
     raise SystemExit
 if not todo:break
 seen.update(todo)
 rows=[r[:4]+r[4+j:]+r[4:4+j] for r in todo for j in range(4)]
 assert all(all(x+y>0 and isqrt(x+y)**2==x+y for x in r[:4] for y in r[4:]) for r in rows)
 (folder/'grids').write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
 sp.run('python3 curves.py > input && ../curves <input > kept && python3 exact.py',cwd=folder,shell=True,check=True)
 for line in (folder/'extra').read_text().splitlines():
  i,_,x=line.split()
  r=rows[int(i)]
  s=canon(r[4:],r[:4]+(F(x),))
  assert all(isqrt(a+b)**2==a+b for a in s[:4] for b in s[4:])
  pool.add(s)
 for a in set(r[:4] for r in pool):
  ys=set()
  for r in pool:
   if r[:4]==a:ys.update(r[4:])
  for b in combinations(sorted(ys),5):pool.add(canon(a,b))
 Path('finalgrids').write_text(''.join(' '.join(map(str,r))+'\n' for r in sorted(pool)))
