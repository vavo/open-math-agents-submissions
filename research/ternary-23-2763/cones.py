import numpy as np
import collections
from itertools import product
from time import monotonic
rng=np.random.default_rng(44173)
def proj(n):
 a=np.array(list(product(range(3),repeat=n)),dtype=np.int16)
 return a[a[np.arange(len(a)),np.argmax(a>0,axis=1)]==1]
P=proj(5)
M=proj(7)
ii,jj=np.triu_indices(7)
D=M[:,ii]*M[:,jj]%3
def cap():
 v=np.eye(5,dtype=np.int16)
 for _ in range(7):
  forbidden=np.vstack((v,(v[:,None,:]+v[None,:,:]).reshape(-1,5),(v[:,None,:]-v[None,:,:]).reshape(-1,5)))%3
  t=np.vstack((forbidden,(-forbidden)%3))@np.array([81,27,9,3,1])
  good=P[~np.isin(P@np.array([81,27,9,3,1]),t)]
  if not len(good):return None
  v=np.vstack((v,good[rng.integers(len(good))]))
 return v
def null(A):
 a=A.copy(); piv=[]
 for j in range(28):
  k=len(piv)
  w=np.flatnonzero(a[k:,j])
  if not len(w):continue
  i=w[0]+k;a[[k,i]]=a[[i,k]]
  b=a[k]*a[k,j]%3
  a=(a-a[:,j,None]*b)%3;a[k]=b
  piv.append(j)
 free=sorted(set(range(28))-set(piv))
 N=np.eye(28,dtype=np.int16)[free]
 N[:,piv]=-a[:len(piv),free].T%3
 return N
def ranks(V):
 a=np.zeros((len(V),7,7),dtype=np.int16)
 a[:,ii,jj]=V
 a=(a+a.transpose(0,2,1))*2%3
 r=np.zeros(len(V),int)
 for j in range(7):
  exists=np.arange(7)[None,:]>=r[:,None]
  k=np.argmax(exists*(a[:,:,j]!=0),axis=1)
  g=np.flatnonzero((a[np.arange(len(V)),k,j]!=0)&(k>=r))
  t=r[g]
  a[g,k[g]],a[g,t]=a[g,t].copy(),a[g,k[g]].copy()
  u=a[g,t]*a[g,t,j,None]%3
  a[g]=(a[g]-a[g,:,j,None]*u[:,None,:])%3
  a[g,t]=u
  r[g]+=1
 return r
stats=collections.Counter();seen=set();start=monotonic()
for _ in range(25000):
 K=cap()
 if K is None:continue
 W=np.count_nonzero(M@K[5:]%3,axis=1)+np.count_nonzero(M,axis=1)
 assert W.min()>=4
 sig=tuple(np.bincount(W,minlength=13)[4:])
 if sig in seen:continue
 seen.add(sig);U=null(D[W==4]);assert not (D[W==4]@U.T%3).any()
 if len(U)<=6:
  forms=np.array(list(product(range(3),repeat=len(U))),dtype=np.int16)@U%3
  h=np.bincount(ranks(forms),minlength=8)
  stats[len(U),int(np.max(np.flatnonzero(h)))]+=1
  if not h[2:].sum():print('excluded spectrum sample',sig,K[5:].tolist(),h.tolist(),flush=True)
 else:stats[len(U),8]+=1
 if monotonic()-start>95:break
print('samples by nullity and maximum rank (8 not checked)',len(seen),sorted(stats.items()),flush=True)
