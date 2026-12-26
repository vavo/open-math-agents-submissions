from math import isqrt,prod
from itertools import product
from collections import Counter
import json
def square(a):return a>=0 and isqrt(a)**2==a
def halves(R):
 return [[prod((r+t) for j,t in enumerate(s) if j!=i) for i,r in enumerate(s)] for signs in product([1,-1],repeat=4) for s in [[R[0]]+[x*y for x,y in zip(R[1:],signs)]]]
out=[]
for idx,line in enumerate(open('grids')):
 v=list(map(int,line.split()));A=v[:4];B=v[4:]
 root=[[isqrt(x+y) for y in B] for x in A]
 hs=[halves(r) for r in root]
 for mask in range(16):
  chosen=[j for j in range(4) if mask>>j&1]
  h=hs[chosen[0]] if mask else [[x*y for x,y in zip(a,hs[0][0])] for a in hs[0]]
  for t in chosen[1:]:h=[[x*y for x,y in zip(a,hs[t][0])] for a in h]
  for j,x in enumerate(h):
   if (mask or j) and all(map(square,x)):out.append((idx,mask,j))
print('survivors',len(out),Counter(m for i,m,j in out))
print(out[:17])
json.dump(out,open('lift','w'))
