from math import gcd
from collections import Counter
def pf(x):
 a=[]
 i=3
 while i*i<=x:
  if x%i==0:
   a.append(i)
   while x%i==0:x//=i
  i+=2
 if x>1:a.append(x)
 return a
def nxt(x,p,coeff):
 hi=x*(1<<(x.bit_length()-1))
 for q in coeff:
  for e in range(q*2,hi,q*2):
   if (e&x).bit_count()==1:hi=e;break
 if hi<=p:return []
 return sorted({y for q in coeff for y in range(((p-1)//(2*q))*2*q+q,hi,2*q) if y>=p and (y&x)==1})
def trail(u,b,depth):
 if len(u)>=depth:return u
 v=u[-1]
 best=u
 for w in nxt(v,b+1,pf(v)):
  if w in u or max(pf(w))<=b:continue
  if any(gcd(w,t)>1 and w&t==1 and w<r for t,r in zip(u,u[1:])):continue
  cur=trail(u+[w],b,depth)
  if len(cur)>len(best):best=cur
 return best
import sys
count=Counter()
for line in sys.stdin:
 x,y=map(int,line.split())
 b=max(pf(x))
 if max(pf(y))<=b:continue
 u=trail([x,y],b,8)
 count[y>x,len(u)]+=1
 if len(u)>=5 and count[y>x,len(u)]<=3:print(b,u,flush=True)
print(count)
