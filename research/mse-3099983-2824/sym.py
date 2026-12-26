from tri import *
from itertools import combinations,product
from math import prod
def sq(x):
 return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def graph(t,H):
 T=[2*i*i for i in t]
 b=sum(T);c=sum(i*j for i,j in combinations(T,2))
 def add(P,Q):
  if P is None:return Q
  if Q is None:return P
  x,y=P;u,v=Q
  if u==x:
   if v+y==0:return None
   m=F(3*x*x+2*b*x+c,2*y)
  else:m=F(v-y,u-x)
  a=m*m-b-x-u
  return a,m*(x-a)-y
 def points(x):
  y=isqrt(prod(x+v for v in T))
  assert y*y==prod(x+v for v in T)
  w=[None]
  for j in range(H):w.append(add(w[-1],(x,y)))
  return w+[None if P is None else (P[0],-P[1]) for P in w[:0:-1]]
 X,Y,Z=map(points,T)
 vals={}
 for i in range(H+1):
  for j in range(-H if i else 0,H+1):
   q=add(X[i],Y[j])
   for k in range(-H if i or j else 1,H+1):
    w=add(q,Z[k])
    if w and w[0] not in T:vals.setdefault(w[0],(i,j,k))
 return vals
def edges(vals):
 X=list(vals);adj=[(1<<len(X))-1]*len(X)
 for p in (107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211):
  b=[p if a.denominator%p==0 else a.numerator*pow(a.denominator,-1,p)%p for a in X]
  cols=[0]*(p+1)
  for i,y in enumerate(b):cols[y]|=1<<i
  sqs=list(set(y*y%p for y in range(p)))
  masks=[cols[p]]*p+[(1<<len(X))-1]
  for j,m in enumerate(cols[:-1]):
   if m:
    for s in sqs:masks[(s-j)%p]|=m
  for i,x in enumerate(b):adj[i]&=masks[x]
 for i,m in enumerate(adj):
  m >>=i
  while m:
   j=(m&-m).bit_length()-1
   if sq(X[i]+X[j+i]):yield vals[X[i]],vals[X[j+i]]
   m&=m-1
if __name__=='__main__':
 for t in [(89,191,329),*list(triples(4))]:
  v=graph(t,5)
  e=list(edges(v))
  print(t,len(v),len(e),e[:12],flush=True)
