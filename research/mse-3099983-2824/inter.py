from base import *
from sym import graph,sq
from collections import defaultdict
from time import monotonic
data=Path('receiptT').read_text().splitlines()
assert data[1].split()[0]==sha256(Path('intersect.cpp').read_bytes()).hexdigest()
assert data[-2]=='EXIT 0' and data[-3]=='END'
hits=defaultdict(list)
stats={}
for row in data[3:-3]:
 tag,i,*z=row.split();i=int(i)
 if tag=='G':stats[i]=tuple(map(int,z))
 else:
  assert tag=='C'
  hits[i].append(tuple(map(int,z)))
assert len(stats)==len(tr)
summary=Counter()
for i,t in enumerate(sorted(tr)):
 a,b,c,fac=pick(t)
 D=(b*b-a*a)//2
 factors=[1]
 for p,e in fac.items():
  xs=factors[:]
  for k in range(1,e+1):factors.extend([x*p**k for x in xs])
 n,count,k=stats[i]
 assert n==(len(factors)+1)//2 and count==len(hits[i])
 summary['pairs']+=n*7855
 summary['modular']+=count
 T={2*y*y for y in t}
 extra=set()
 for h,r,s in hits[i]:
  f=factors[h];g=D//f
  x=F(g*s*s-f*r*r,r*s)**2-2*a*a
  assert sq(x+2*a*a) and sq(x+2*b*b)
  if sq(x+2*c*c):extra.add(x)
 assert T<=extra,(t,T-extra)
 X=extra-T
 if not X:continue
 summary['seeds']+=1;summary['exact']+=len(X)
 V=graph(t,4)
 fresh=X-set(V)
 summary['fresh']+=len(fresh)
 if not fresh:continue
 for x in fresh:
  for y in X|set(V):
   if sq(x+y):
    summary['edge']+=1
    print('E',t,x,y)
print('summary',summary,'min primes',min(u[-1] for u in stats.values()))
