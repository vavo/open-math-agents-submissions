from math import gcd
from functools import lru_cache
@lru_cache(None)
def steps(d):
 return [(h,d+h) for h in range(1,d+1,2) if d%h==0]
def back(a,m,d,k):
 if k==0 or (d>a and (d-a-1)%m==0):return True
 r=a+1
 g=gcd(r,m)
 return any(r%gcd(h,m)==0 and h%gcd(w,g)==0 and back(r,m,w+2,k-1) for h,w in steps(d))
for a,d,k in [(8,1,2),(16,1,5),(133,2,8)]:
 for m in range(1,5000000,2):
  if not back(a,m,d,k):
   print(a,d,k,m,flush=True)
   break
