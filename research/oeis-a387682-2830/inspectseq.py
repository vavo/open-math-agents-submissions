from math import gcd
from collections import Counter
from pathlib import Path
x=[int(l.split()[1]) for l in Path('known').read_text().splitlines()]
def factors(m):
 f=set();p=2
 while p*p<=m:
  while m%p==0:f.add(p);m//=p
  p+=1
 if m>1:f.add(m)
 return f
seen=set();fresh=[]
for i,v in enumerate(x):
 F=factors(v)
 for p in F-seen:fresh.append((i,p,v//p))
 seen|=F
print(len(seen),max(seen),max(x))
print('debut',[(i,p,q) for i,p,q in fresh if q!=1][:24],Counter(q for i,p,q in fresh).most_common(10))
print('primes',len([i for i,v in enumerate(x) if factors(v)=={v}]))
print('neighbors',Counter(tuple(x[i+j]//p if x[i+j]%p==0 else -int(x[i+j]>p) for j in range(1,4)) for i,p,q in fresh if q==1 and i<len(x)-4).most_common(10))
for i,p,q in fresh[-12:]:print(i+1,p,x[i-2:i+6])
