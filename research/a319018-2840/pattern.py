from wall import *
from collections import defaultdict
def groups(B,q):
 cl=defaultdict(list)
 for x,y in B:
  u,v=(x+q//2)//q,(y+q//2)//q
  cl[u,v].append((x-u*q,y-v*q))
 return {k:tuple(sorted(v))for k,v in cl.items()}
if __name__=='__main__':
 b=actual(1024)
 for q in (256,128,64,32):
  C=groups({z for z,t in b.items()if t==1024-q},q)
  for c in sorted(set(C.values())):print(q,c,[k for k,v in sorted(C.items())if v==c])
