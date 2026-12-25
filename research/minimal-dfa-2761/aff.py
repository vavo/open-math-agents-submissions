from stats import *
from fractions import Fraction as Q
def ker(rows,n,p=1000003):
 d={}
 for s in rows:
  v=s[:]
  for j,w in d.items():
   if v[j]:v=[(a-v[j]*b)%p for a,b in zip(v,w)]
  for i,x in enumerate(v):
   if x:
    r=pow(x,-1,p)
    d[i]=[y*r%p for y in v];break
 ans=[]
 for i in range(n):
  if i not in d:
   a=[0]*n;a[i]=1
   for j,w in reversed(d.items()):a[j]=-sum(x*y for x,y in zip(w,a))%p
   ans.append(a)
 return ans
def spaces(A):
 n=len(A)
 return [ker([[s>>j&1 for j in range(n)] for s in orbit(A[:i]+A[i+1:],n)],n) for i in range(n)]
def minbad(A):
 n=len(A);W=spaces(A)
 for k in range(2,n+1):
  for c in itertools.combinations(range(n),k):
   B=ker([row for i in c for row in W[i]],n)
   if not any(sum(r)%1000003 for r in B):return (k,len(B))
 return ('none',)
if __name__=='__main__':print(collections.Counter(map(minbad,samples())))
