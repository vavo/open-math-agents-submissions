import math
from collections import defaultdict
from itertools import product
def sf(k):
 for i in range(2,math.isqrt(k)+1):
  while k%(i*i)==0:k//=i*i
 return k
def search(N):
 p=defaultdict(list)
 for a,b in product(range(1,N+1),repeat=2):
  if math.gcd(a,b)==1:p[sf(a*b)].append((a,b))
 best=[]
 for q,pairs in p.items():
  if q==1:continue
  for i,j,k in [(1,9,11),(1,11,9),(9,11,1)]:
   for c,d in pairs:
    e=c-k*d
    if e<=0:continue
    for a,b in pairs:
     f=i*a+j*b
     m=a*a+b*b
     g=math.gcd(math.gcd(f,e),10)
     det=(100*m*d*d+m*e*e+d*d*f*f)//(g*g)
     if det>=1000:continue
     good=any(((a*u)**2+(b*u)**2+(d*v)**2+((e*v-f*u)//10)**2)%8==7 and (e*v-f*u)%10==0 for u,v in product(range(40),repeat=2))
     if good:best.append((det,q,i,j,k,a,b,c,d,e,f,g))
 return best
for row in sorted(search(60))[:18]:print(*row)
