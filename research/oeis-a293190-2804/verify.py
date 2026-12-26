from screen import intervals,probable
from math import gcd,isqrt
from functools import lru_cache
import sys,json
sieve=bytearray([1])*200001
primes=[]
for p in range(2,len(sieve)):
 if sieve[p]:
  primes.append(p)
  if p*p<len(sieve):sieve[p*p::p]=bytes((len(sieve)-1-p*p)//p+1)
proofs={}
@lru_cache(None)
def prove(n,z=0):
 if n<=200000:return n>1 and bool(sieve[n])
 if not probable(n):return False
 fac={}
 for m in ([2,z-1,z+1] if z else [n-1]):
  for p in primes:
   if p*p>m:break
   while m%p==0:
    fac[p]=fac.get(p,0)+1
    m//=p
  if m>1 and prove(m):fac[m]=fac.get(m,0)+1
 F=1;cert=[]
 for p in sorted(fac,reverse=True):
  for w in range(2,80):
   if pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//p,n)-1,n)==1:
    cert.append((p,fac[p],w));F*=p**fac[p];break
  if F*F>n:
   proofs[n]=cert
   return True
 return False
out=[]
for x,y,a,e,b,f in intervals(sys.argv[1]):
 for z in range(x,y+1):
  if prove(2*z*z-1,z):
   out.append((x,y,z));break
 else:print('unresolved',x,y,flush=True)
json.dump([out,proofs],open(sys.argv[2],'w'))
print('certified',len(out),'nodes',len(proofs),'last',out[-1])
