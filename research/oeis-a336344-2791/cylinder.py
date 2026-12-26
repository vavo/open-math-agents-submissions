import sys,math
from dyad import D
def divs(x):
 ds=[1]
 for p in [2,3,5,7,11,13,17,19,23]:
  a=ds[:]
  while x%p==0:
   x//=p;a=[p*y for y in a];ds+=a
 assert x==1
 return sorted(ds)
def forms(L):
 for p in divs(L):
  if L%(2*p*p):continue
  for u in divs(L//(2*p*p)):
   if u>p:break
   if math.gcd(u,p)!=1:continue
   for h in divs(L//(2*p*p*u)):
    w=2*u*p*p*h*(h//math.gcd(2*u*p,h))**2
    if L%w:continue
    for a in (-h,h):
     if u!=p or a<0:yield w,u,p,a
def find(A,B,r):
 m=2**A;L=m*B
 missing=set(range(B))
 leaves=[]
 for w,u,p,a in sorted(forms(L)):
  q=w//math.gcd(w,m)
  for j in sorted({x%q for x in missing}):
   n=(r+j*m)%w+3*w
   k,b=divmod(n*u+a,p)
   if b or math.gcd(n,k)!=1 or k>n or D(n,k):continue
   missing.difference_update(range(j,B,q))
   leaves.append((w,u,p,a,j,q))
  if not missing:break
 return missing,leaves
if __name__=='__main__':
 for A in [8,11,14,17,20,23,26,29]:
  for b in [3,5,7,9]:
   miss,leaves=find(A,3**b,2)
   print(A,b,len(miss),len(leaves),sorted(miss)[:4],flush=True)
   if not miss:break
