import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
from collections import Counter
def lists(m):
 if m==0:yield ();return
 for i in range(m):
  for tail in lists(m-1-i):
   yield (i,)+tail
def eligible(x):
 if len(x)==1:return x==(0,)
 return all(x[1:-1])
def col(x):
 out=Counter();s=0
 out[sum(x)+len(x)]+=1
 for k in x:
  if k:out[k]-=1
  if k!=s:out[min(s,k),max(s,k)]+=1 if s<k else -1
  s+=k+1
 return out
def both(x):
 d=col(x)
 d.update(col(x[::-1]))
 return d
def solve(n,order):
 root=col((n,))
 for i in range(n):root.update(col((i,n-1-i)))
 del root[n+1]
 cols=[];names=[]
 for m in range(1,n+1):
  for x in lists(m):
   if not eligible(x) or x>x[::-1]:continue
   if m<n:
    names.append(('pair',x));cols.append(both(x))
   if x==x[::-1] and (m<n or x[0]==0):
    a=col(x);a[-m]+=1
    if len(x)%2 and x[len(x)//2]:a[-x[len(x)//2]]-=1
    names.append(('axis',x));cols.append(a)
 root[-n]=-1
 keys={k:i for i,k in enumerate(set(root).union(*cols))}
 r,c,v=zip(*((keys[k],j,w)for j,x in enumerate(cols)for k,w in x.items() if w))
 A=csc_matrix((v,(r,c)),shape=(len(keys),len(cols)))
 b=np.array([-root[k] for k in keys])
 res=milp(np.zeros(len(cols)),integrality=order,bounds=Bounds(0,np.inf),constraints=LinearConstraint(A,b,b),options={'time_limit':15})
 print(n,len(cols),order,res.status,flush=True)
 if res.success and order:
  y=np.rint(res.x).astype(int)
  assert np.all(y>=0) and np.all(A@y==b)
  print('integer solution',[(int(y[j]),names[j]) for j in range(len(y)) if y[j]],flush=True)
for n in range(1,20):
 solve(n,0)
 solve(n,1)
