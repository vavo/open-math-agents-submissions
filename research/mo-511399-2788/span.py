from math import gcd,isqrt,prod
from itertools import product
import sys
def explore(a,b,c,*xs):
 A=a*b*c;B=a*b+a*c+b*c;C=a+b+c
 roots=(-a*b,-a*c,-b*c)
 def F(x):return prod(1+d*x for d in (a,b,c))
 def neg(P):
  if P is None:return None
  x,y,z=P
  return x,-y,z
 def add(P,Q):
  if P is None:return Q
  if Q is None:return P
  x,y,z=P;r,s,t=Q
  u=x*t*t;v=r*z*z
  if u==v:
   if not y or y*t**3!=s*z**3:return None
   m=3*x*x+2*B*x*z*z+A*C*z**4
   h=2*y
   u=v=x;t=1
  else:
   m=y*t**3-s*z**3;h=u-v
  g=gcd(m,h);m//=g;h//=g
  d=z*t*h
  j=m*m-B*d*d-(u+v)*h*h
  k=m*(u*h*h-j)-y*(t*h)**3
  g=isqrt(gcd(j,d*d))
  assert j%(g*g)==k%(g**3)==d%g==0
  return j//g**2,k//g**3,d//g
 points=[(x*A,A*isqrt(F(x)),1) for x in [0]+list(xs)]
 n=0;seen=set()
 def visit(i,P):
  nonlocal n
  if i==len(points):
   if P is None:return
   j,k,d=P;n+=1
   if j>0 and j%(A*d*d)==0:
    q=j//(A*d*d);assert F(q)==isqrt(F(q))**2
    seen.add(q)
   for e in roots:
    den=j-e*d*d
    if den==0:continue
    num=e*den+prod(e-f for f in roots if e!=f)*d*d
    if num>0 and num%(A*den)==0:
     q=num//(A*den);assert F(q)==isqrt(F(q))**2
     seen.add(q)
   return
  visit(i+1,P)
  for R in choices[i][:2 if P is None else 4]:visit(i+1,add(P,R))
 choices=[]
 for P in points:
  D=add(P,P);choices.append([P,D,neg(P),neg(D)])
 visit(0,None)
 assert set(xs)<=seen
 return n,sorted(seen-set(xs))
N=0
for l in list(open('lift'))+[l for l in open('examples.txt') if len(l.split())==8]+['1 2 53 1 8 12 25 840','1 24 97 1 3 5 26 3480']:
 data=list(map(int,l.split()))
 n,hits=explore(*data);N+=n
 print(data[1],n,hits,flush=True)
print('total',N)
