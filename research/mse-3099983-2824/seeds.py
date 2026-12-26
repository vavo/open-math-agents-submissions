from zipfile import ZipFile
from itertools import combinations
from math import gcd,isqrt
import json
from pathlib import Path
def good(t):return t>=0 and isqrt(t)**2==t
grids=set()
def add(A,B):
 a=min(A)
 x=sorted(i-a for i in A)
 y=sorted(i+a for i in B)
 assert len(set(x))==4 and len(set(y))==5
 if any(not good(i+j) for i in x for j in y):return
 s=gcd(*(isqrt(i+j) for i in x for j in y))
 grids.add(tuple(t//s**2 for t in x+y))
z=ZipFile('../../MSE3099983-projective.zip')
for f in ('public309','seven309','wide309','near309'):
 for s in z.read(f).decode().splitlines():
  v=list(map(int,s.split()))
  n=5 if f=='near309' else 4
  for a,b in [(v[:n],v[n:]),(v[n:],v[:n])]:
   for A in combinations(a,4):
    for B in combinations(b,5):add(A,B)
 print(f,len(grids))
for k in (79560,51480):
 a=[i*i-360**2 for i in [360,24696,39060,81480,131460]]
 b=[i*i for i in [360,19240,41535,k,161928]]
 for A in combinations(a,4):add(A,b)
 for B in combinations(b,4):add(B,a)
print('total',len(grids),'max',max(map(max,grids)))
Path('grids').write_text(''.join(' '.join(map(str,r))+'\n' for r in sorted(grids)))
