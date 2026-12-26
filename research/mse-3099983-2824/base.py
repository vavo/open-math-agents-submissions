from math import prod
from seed2 import *
def fac(n):
 d=[]
 i=2
 while i*i<=n:
  if n%i==0:
   e=0
   while n%i==0:n//=i;e+=1
   d.append((i,e))
  i+=1 if i==2 else 2
 if n>1:d.append((n,1))
 return d
def diff(a,b):
 g=gcd(a,b)
 t=Counter()
 for n in (g,g,(b-a)//(2*g),(b+a)//g):
  t.update(dict(fac(n)))
 assert prod(p**e for p,e in t.items())==(b*b-a*a)//2
 return t
def cost(t):return prod(e+1 for e in t.values())
def pick(t):
 a,b,c=t
 p,q=diff(a,b),diff(a,c)
 if cost(p)>cost(q):return a,c,b,q
 return a,b,c,p
if __name__=='__main__':
 u=[cost(pick(t)[-1]) for t in tr]
 print(len(u),min(u),max(u),sum(u))
