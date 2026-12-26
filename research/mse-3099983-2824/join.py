from curves import *
from fractions import Fraction as F
from math import gcd,lcm
from collections import defaultdict
def canon(a,b):
 a,b=sorted(a),sorted(b)
 s=a[0]
 v=[F(x-s) for x in a]+[F(y+s) for y in b]
 k=lcm(*(x.denominator for x in v))
 v=[int(x*k) for x in v]
 g=gcd(*v)
 return tuple(x//g for x in v)
def cores(grids):
 z=defaultdict(set)
 for row in grids:
  a,b=row[:4],row[4:]
  for j in range(5):
   c=b[:j]+b[j+1:]
   r=canon(a,c)
   z[r].add(F(b[j]*r[1],a[1]))
 return z
grids={tuple(map(int,line.split())) for line in open('grids')}
orig={canon(r[:4],r[4:]) for r in grids}
assert len(orig)==len(grids)
raw={(i,j):(a,b) for i,j,a,b,d in data()}
new=set()
for line in open('extra'):
 i,j,x=line.split()
 a,b=raw[int(i),int(j)]
 new.add(canon(b[:4],a+[F(x)]))
print('unique, fresh',len(new),len(new-orig))
z=cores(orig|new)
print('cores, max, double',len(z),max(map(len,z.values())),sum(len(v)>1 for v in z.values()))
n=0
for r in z:
 a,b=r[:4],r[4:]
 op=canon(b,a)
 if op not in z:continue
 for u in z[r]:
  for v in z[op]:
   x=v*F(b[1]-b[0],op[1])-b[0]
   s=x+u
   n+=1
   if s>=0 and isqrt(s.numerator)**2==s.numerator and isqrt(s.denominator)**2==s.denominator:print("SOLVED",r,x,u)
print('cross checks',n)
with open('fresh','w') as out:
 for r in sorted(new-orig):
  assert all(isqrt(x+y)**2==x+y for x in r[:4] for y in r[4:])
  print(*r,file=out)
