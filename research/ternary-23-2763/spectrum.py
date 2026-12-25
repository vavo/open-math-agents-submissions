from math import comb
from itertools import combinations_with_replacement
n=23
w=range(11,24)
def kraw(j,i):
 return sum((-1)**h*2**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(j+1))
def lines():
 for t in combinations_with_replacement(w,4):
  if sum(t)%3:continue
  length=sum(t)//3
  if length>23 or length<max(t):continue
  yield t
L=list(lines())
# Quadratic weight split. Classify by rank and square class of det of nonsingular part.
def counts(d,sign):
 cnt=[1,0,0]
 for i in range(d):
  a=sign if i==0 else 1
  cnt=[cnt[j]+2*cnt[(j-a)%3] for j in range(3)]
 return [(v*3**(8-d)-(j==0))//2 for j,v in enumerate(cnt)]
if __name__=='__main__':
 print('lines',len(L),flush=True)
 from scipy.optimize import linprog
 import numpy as np
 ks=np.array([[kraw(j,i) for i in w] for j in range(24)],dtype=float)
 upper=np.array([kraw(j,0)/2 for j in range(24)],dtype=float)
 scales=np.maximum(np.abs(ks).max(axis=1),upper)
 ks/=scales[:,None];upper/=scales
 rows=np.array([[int(i%3==b) for i in w]for b in range(3)])
 # Directed line incidences p_{ij} use a distinct ordered pair of projective codewords.
 # Each projective weight i occurs on 1093 lines. For each i, residual projection
 # on its 23-i zeros has dual minimum distance >=4. First three binomial moments exact.
 eq=[];rhs=[]
 for i in w:
  for h in range(4):
   a=[0]*len(w)
   a[i-11]=-((3**(7-h)*comb(23-i,h)*2**h) if h else 3**7-1)/2
   eq.append(a+[t.count(i)*(comb(sum(t)//3-i,h) if i in t else 0) for t in L])
   rhs.append(0)
 # Ordered pairs of residue classes and of a given weight vs class.
 for i in w:
  for j in range(3):
   eq.append([0]*13+[t.count(i)*(sum(a%3==j for a in t)-(i%3==j)) for t in L])
   rhs.append(0)
 rid=len(eq)-39
 extra=[]
 for i in w:
  for j in range(4,24-i):
   def K(u):return sum((-1)**h*2**(j-h)*comb(u,h)*comb(23-i-u,j-h) for h in range(j+1))
   a=[0]*13;a[i-11]=-comb(23-i,j)*2**j
   extra.append(a+[-2*t.count(i)*K(sum(t)//3-i) if i in t else 0 for t in L])
 for j in range(4):
  eq.append(ks[j].tolist()+[0]*len(L));rhs.append(-upper[j] if j else 3280)
 for row in rows:eq.append(row.tolist()+[0]*len(L))
 ub=np.pad(-ks[4:],((0,0),(0,len(L))))
 extra=np.array(extra,dtype=float)
 extra/=np.abs(extra).max(axis=1)[:,None]
 ub=np.vstack((ub,extra))
 ubval=np.r_[upper[4:],np.zeros(len(extra))]
 for d in range(1,9):
  for sign in [1,-1]:
   c=counts(d,sign)
   for i in w:
    for j in range(3):eq[rid+3*(i-11)+j][i-11]=-c[j]+int(i%3==j)
   scale=np.maximum(1,np.max(np.abs(eq),axis=1))
   M=np.array(eq)/scale[:,None];bvec=np.array(rhs+c)/scale
   def solve(obj):
    for alg in ('highs-ds','highs-ipm'):
     ans=linprog(np.pad(obj,(0,len(L))),ub,ubval,M,bvec,method=alg)
     if ans.success:return ans
    return ans
   res=solve(np.zeros(13))
   if not res.success:print(d,sign,res.message[:40],flush=True);continue
   b=[]
   for i in range(13):
    obj=np.eye(13)[i]
    mn,mx=solve(obj),solve(-obj)
    b.append((round(mn.fun,2) if mn.success else None,round(-mx.fun,2) if mx.success else None))
   print(d,sign,c,b,flush=True)
