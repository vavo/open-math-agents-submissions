from math import log,comb
from itertools import combinations_with_replacement
def layer(w):
 n=len(w)
 a=[{0:1}]+[{} for _ in w]
 for i,h in enumerate(w):
  for j in range(i,-1,-1):
   for k,v in a[j].items():a[j+1][k+h]=a[j+1].get(k+h,0)+v
 d=[sum(v*log(v) for v in f.values())/comb(n,k) for k,f in enumerate(a)]
 u=[log(comb(n,k))-v for k,v in enumerate(d)]
 for k in range(1,n//2+1):
  yield (2*d[k]-d[k-1]-d[k+1])/(1/k+1/(n-k)),u[k-1]+u[k+1]-2*u[k],k,w
if __name__=='__main__':
 for n in range(3,16):
  q=[v for w in combinations_with_replacement(range(7),n-1)for v in layer((0,)+w)]
  print(n,max(q),max(q,key=lambda v:v[1]),flush=True)
  if max(q)[0]>1.0001:break
