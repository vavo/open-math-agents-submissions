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
C=Counter()
for line in open(__import__("sys").argv[1]):
 p,k,y=map(int,line.split())
 for z in nxt(y,p,[p]+pf(k)):
  if z==p or (z<y and z%p==0 and (z&p)==1):continue
  f=pf(z)
  C[2]+=1
  if max(f)>p:C['new']+=1
  for w in nxt(z,p,f):
   if w in (y,p) or (w<y and w%p==0 and (w&p)==1):continue
   C[3]+=1
   print(p,k,y,z,w,pf(w),flush=True)
   for v in nxt(w,p,pf(w)):
    if v in (p,y,z):continue
    if any(v<b and gcd(v,a)>1 and (v&a)==1 for a,b in [(p,y),(y,z)]):continue
    C[4]+=1;print("long",p,k,y,z,w,v,flush=True)
print(C)
