from collections import defaultdict
from itertools import combinations
from math import gcd,lcm
from time import monotonic

def rows(p):
 n=len(p)
 by=defaultdict(list)
 for i,j in combinations(range(n),2):
  x,y=(b-a for a,b in zip(p[i],p[j]))
  k=gcd(x,y)*(1 if y>0 or y==0 and x>0 else -1)
  if k<0:i,j=j,i
  by[x//k,y//k].append((i,j,abs(k)))
 for pairs in sorted(by.values(),key=len):
  pairs=[(i,j,k) for i,j,k in pairs if not any(u==i and h<k for u,v,h in pairs)]
  assert len(pairs)%2==0
  den=lcm(*(k for i,j,k in pairs))
  for sign in (1,-1):
   E=[]
   for i,j,k in pairs:
    row=[0]*(2*n)
    row[i]=-sign*den//k;row[j]=-row[i]
    row[i+n]=row[j+n]=den//k
    E.append(tuple(row))
   yield E

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def cut(V,f,eq):
 plus=[];minus=[];out={}
 bit=1<<max(k.bit_length() for k in V.values())
 for x,m in V.items():
  t=dot(f,x)
  if t==0:out[x]=m
  elif t>0:
   plus.append((t,x))
   if not eq:out[x]=m|bit
  else:minus.append((-t,x))
 for t,x in plus:
  if V[x]==0:
   out={} if eq else {x:bit}
   for y in V:
    s=dot(f,y)
    z=[t*b-s*a for a,b in zip(x,y)]
    g=gcd(*z)
    if g:out[tuple(a//g for a in z)]=V[y]
   return out
 masks=[m for m in V.values() if m]
 for t,x in plus:
  for s,y in minus:
   mask=V[x]|V[y]
   if any(m not in (V[x],V[y]) and not (m&~mask) for m in masks):continue
   z=[s*a+t*b for a,b in zip(x,y)]
   g=gcd(*z)
   if g:out[tuple(a//g for a in z)]=mask
 return out
