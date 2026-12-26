from comps import *
def record(b,t,start):
 F,H=get(b,t)
 o={u:u for u in F}
 out=defaultdict(set)
 for i in range(1,start+1):
  n={v for u in F for v in near(u) if v not in H}
  H|=F|n
  no={}
  for u in n:
   pp=[z for z in near(u) if z in F]
   if len(pp)==1:
    z=o[pp[0]]
    no[u]=z
    out[z].add((i,u[0]-z[0],u[1]-z[1]))
  o=no;F=set(no)
 return out
from collections import defaultdict
if __name__=='__main__':
 b=actual(512)
 q=32
 for m in (1,3,7,15):
  A=record(b,m*q,q//2)
  for (x,y),v in sorted(A.items()):
   if x%q or y%q:continue
   if y%(4*q)==q and y!=m*q:v={(i,u,-w)for i,u,w in v}
   print(m,x//q,y//q,len(v),hash(frozenset(v)),sorted((u,w)for i,u,w in v if i==q//2))
