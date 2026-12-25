from itertools import combinations
from math import isqrt,prod
def mul(x,y):
 # powers of z^5=1, s^2=-23
 out=[(0,0)]*5
 for i,(a,b) in enumerate(x):
  for j,(c,d) in enumerate(y):
   k=(i+j)%5
   u,v=out[k];out[k]=(u+a*c-23*b*d,v+a*d+b*c)
 return out
def norm(e):
 x=[(int(i in e),int(i==0)) for i in range(5)]
 y=[(x[-i][0],-x[-i][1]) for i in range(5)]
 m=[(58*int(i==0)-a,-b) for i,(a,b) in enumerate(mul(x,y))]
 a=[(1,0)]+[(0,0)]*4
 power=2 if sum(e)==5 else 4
 for j in range(1,power+1):a=mul(a,[m[(i*j)%5] for i in range(5)])
 assert len(set(a[1:]))==1 and a[1][1]==a[0][1]
 return a[0][0]-a[1][0]
ns=set()
for e in combinations(range(5),2):
 n=norm(e)
 print(e,n);ns.add(n)
primes=(985471,19,59,659,1709)
assert ns=={985471,19*59,659*1709}
for p in primes:
 assert all(p%d for d in range(2,isqrt(p)+1))
 print(p,next(i for i in range(1,23) if pow(p,i,115)==71))
