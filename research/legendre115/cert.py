from relax import *
from math import cos,pi
def vec(n,k):
 t=[round(10**7*cos(2*pi*j*k/n)) for j in range(n)]
 t[0]-=sum(t)
 return [sum(x*y for x,y in zip(t,t[j:]+t[:j]))*(1 if j==0 else 2) for j in range(n//2+1)]
F=[vec(5,i) for i in (1,2)]
G=[vec(23,i) for i in range(1,12)]
def reject(r):
 c=[sig(r,i) for i in range(3)]
 for f in F:
  x=[f[0]*i+f[1]*j+f[2]*k for i,j,k in zip(*c)]
  for g in G:
   if sum(t*u for t,u in zip(x,g))>58*f[0]*g[0]:return True
 return False
M=bs()
stats=Counter()
with open(sys.argv[1]+'.survivors','w') as fd:
 for a,b in pairs(sys.argv[1]):
  stats['compressed']+=1
  for mode in (2,3):
   for r in rows(a,mode):
    stats['rows']+=1
    x,y=keys(r)
    z=(1346-x,1288-y)
    if z not in M:continue
    stats['five']+=1
    if reject(r):continue
    stats['pass']+=1
    print(mode,''.join(map(str,b)),','.join(map(str,r)),len(M[z]),file=fd)
print(stats)
