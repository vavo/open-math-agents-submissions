from orbit import neigh
from math import isqrt
def prefix(p,k):
 m=2*p+13
 hs=[]
 for i in range(k):
  if neigh(m+3,3,True)!=6 or neigh(m+9,6,False)!=4: break
  h=neigh(m+13,4,True)
  if h<7 or neigh(m+13+h,h,False)!=3: break
  m+=13+h
  hs.append(h)
 return hs
if __name__=='__main__':
 best=0
 for p in range(61,3000000,60):
  if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
  r=prefix(p,6)
  if len(r)>best:
   m,d=p-1,1
   for i,a in enumerate([1,p,2,4,2,5,3]+[a for h in r for a in [6,4,h,3]]):
    assert a==d
    m+=d
    d=neigh(m,d,i%2==0)
   best=len(r)
   print(p,r,flush=True)
   if best>=5:break
