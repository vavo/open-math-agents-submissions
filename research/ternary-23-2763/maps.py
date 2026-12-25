from itertools import product, permutations
import re
from pathlib import Path
def maps(rows):
 v=list(zip(*rows))
 def act(g):
  return [sum(x*y for x,y in zip(g,c))%3 for c in v]
 linear={tuple(act(x)) for x in product(range(3),repeat=3)}
 for i in range(17):
  for j in range(i):
   if v[i]==v[j]:
    a=list(range(1,18));a[i],a[j]=a[j],a[i];yield a
 for i,j,k in permutations(sorted(set(v)),3):
  for ej,ek in product([1,2],repeat=2):
   mat=[i,tuple(ej*x%3 for x in j),tuple(ek*x%3 for x in k)]
   used=set();a=[]
   for c in v:
    t=tuple(sum(c[l]*mat[l][m] for l in range(3))%3 for m in range(3))
    s=next((x for x in t if x),0)
    t=tuple(x*s%3 for x in t)
    h=next((h for h,p in enumerate(v) if h not in used and p==t),None)
    if h is None:break
    a.append((h+1)*(1 if s==1 else -1));used.add(h)
   if len(used)==17:
    assert all(tuple(r[abs(h)-1]*(1 if h>0 else -1)%3 for h in a) in linear for r in rows)
    yield a
out=[]
for j,line in enumerate(open('rows.txt')):
 rows=[list(map(int,s)) for s in re.findall('[012]{17}',line)]
 assert list(zip(*rows))[:3]==[(0,0,1),(0,1,0),(1,0,0)]
 assert min(sum(sum(x*y for x,y in zip(g,c))%3!=0 for c in zip(*rows)) for g in product(range(3),repeat=3) if any(g))==11
 for a in maps(rows):out.append('{'+str(j)+','+','.join(map(str,a))+'}')
Path('maps.inc').write_text(',\n'.join(out))
print('verified maps',len(out))
