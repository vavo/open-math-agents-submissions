from collections import Counter
from math import prod
def determinant(a):
 n=len(a);prev=1
 for k in range(n-1):
  d=a[k][k]
  assert d
  for i in range(k+1,n):
   for j in range(k+1,n):a[i][j]=(d*a[i][j]-a[i][k]*a[k][j])//prev
  prev=d
 return a[-1][-1]
def polys(x):
 a=[int(j) for j in x]
 a+=a[:0:-1]
 b=[58*(k==0)-sum(r*s for r,s in zip(a,a[k:]+a[:k])) for k in range(23)]
 def eff(i,j):
  return b[i] if j==0 else b[(i-j)%23]+b[(i+j)%23]
 n=determinant([[eff(i,j)-eff(11,j) for j in range(11)] for i in range(11)])
 assert n>0
 return a,b,n
C=Counter(s.split()[3] for s in open('orbit1') if s.startswith('row'))
def cheap(n):
 for p in range(2,2000):
  if n%p:continue
  t=0
  while n%p==0:n//=p;t+=1
  if pow(p,11,23)==22 and t%2:return False
 return n%23 not in [22]
if __name__=='__main__':
 L={x:polys(x)[2] for x in C}
 print(len(C),len(set(L.values())),max(L.values()))
 V=[x for x in L if cheap(L[x])]
 print('remain',len(V),sum(C[x] for x in V),Counter(L.values()).most_common(4));print([(x,L[x]) for x in V[:6]])
 print('H3',L['313321312443'],cheap(L['313321312443']))
