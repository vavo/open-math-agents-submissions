import sys
from math import isqrt,gcd
from collections import Counter
from itertools import combinations
def extra(a,b,c,xs):
 A=a*b*c;B=a*b+b*c+a*c;C=a+b+c
 def F(x):return ((A*x+B)*x+C)*x+1
 ps=[(A*x,A*isqrt(F(x)),1) for x in [0]+xs]
 assert all(y*y==A*A*F(x//A) for x,y,_ in ps)
 roots=[(-a*b,0,1),(-b*c,0,1),(-a*c,0,1)]
 def pair(x,y,n,d):
  g=gcd(n,d)
  n//=g;d//=g
  u=n*n-(B+x)*d*d
  return u,n*(y*d*d-u)-Y*d**3,d
 pool=set(ps+roots)
 for i,(X,Y,_) in enumerate(ps):
  pool.add(pair(2*X,X,3*X*X+2*B*X+A*C,2*Y))
  for T,U,_ in ps[:i]+roots:
   pool.add(pair(X+T,X,Y-U,X-T))
   if U:pool.add(pair(X+T,X,Y+U,X-T))
 hits=set(xs)
 for (x,y,d),(z,w,e) in combinations(pool,2):
  u=x*e*e;v=z*d*d
  if u==v:continue
  h=(u-v)**2
  den=h*d*d*e*e
  r=y*e**3;s=w*d**3
  offset=(u+v)*h+B*den
  for j in (r+s,r-s):
   num=j*j-offset
   if num<=0:continue
   q,t=divmod(num,A*den)
   if not t and q not in hits:
    assert isqrt(F(q))**2==F(q)
    hits.add(q)
 return sorted(hits)
stats=Counter()
with open('lift','w') as f:
 for l in list(open(sys.argv[1]))+['1 2 53 1 8 12 25 840','1 24 97 1 3 5 26 3480','1 7 22 2 17 23 24']:
  a,b,c,*xs=map(int,l.split())
  if len({a,b,c})<3:continue
  xs=sorted(set(xs))
  if len(xs)<3:continue
  ys=extra(a,b,c,xs)
  stats[len(xs),len(ys)]+=1
  if len(ys)>len(xs):print(a,b,c,*ys,file=f,flush=True)
  if len(ys)>=6:print('six',a,b,c,ys,flush=True)
print(stats)
