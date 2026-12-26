from collections import defaultdict
from math import comb
from itertools import combinations
from fractions import Fraction as F

def positive(w,k):
 n=len(w)
 D=defaultdict(list)
 for s in combinations(range(n),k):D[sum(w[i] for i in s)].append(s)
 z=F()
 for f in D.values():
  m=len(f)
  if m==1:continue
  a=[0]*n;b=[[0]*n for _ in w]
  for s in f:
   for i in s:a[i]+=1
   for i,j in combinations(s,2):b[i][j]+=1
  z+=F(2*sum(max(m*b[i][j]-a[i]*a[j],0) for i,j in combinations(range(n),2)),m)
 return z/comb(n,k)
def table(w):
 n=len(w)
 P=[positive(w,k)for k in range(n//2+1)]
 avg=sum(comb(n,k)*P[min(k,n-k)]for k in range(n+1))/2**n
 print(w[:3],n,round(float(max(P)),6),round(float(avg),6),flush=True)
if __name__=='__main__':
 for n in range(4,21):table(range(n))
 for n in range(4,17,2):table([2**i for i in range(n//2)]+[-2**i for i in range(n//2)])
