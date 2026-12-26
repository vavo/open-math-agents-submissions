from math import gcd
from collections import defaultdict
A=[int(x.split()[1])for x in open('bfile') if not x.startswith('#') and x.strip()]
def factors(x):
 d=2
 r=set()
 while d*d<=x:
  if x%d==0:r.add(d)
  while x%d==0:x//=d
  d+=1
 if x>1:r.add(x)
 return r
F=[factors(x)for x in A]
def smooth(n,B):
 if not B:return 1
 count=0
 while n>0:
  count+=smooth(n,B[1:])
  n//=B[0]
 return count
def check(m):
 S=sorted(factors(m))
 cop=[gcd(x,m)==1 for x in A]
 cap=0; prior=defaultdict(int);cnt={};first=one=0
 for i in range(1,len(A)-2):
  if not cop[i] or not cop[i+1]:continue
  for p in F[i]:
   z=A[i+2]
   d=smooth((z-1)//(m*p),[p]+S)
   cnt[p]=max(cnt.get(p,0),d)
   if d>prior[p] and not one:one=i+3
   prior[p]+=1
  if sum(cnt.values())>cap and not first:first=i+3
  if i+3<len(A) and not cop[i+2] and cop[i+3]:cap+=1
 return m, A.index(m)+1, one,first,sum(cnt.values()),cap
print('m position single aggregate demand capacity')
for m in [30,42,70,105,165,210,385,1001,2310]:print(*check(m))
