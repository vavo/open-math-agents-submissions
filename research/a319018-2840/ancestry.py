from comps import *
from pattern import *
def live(b,t,q):
 F,H=get(b,t)
 o={u:u for u in F}
 for i in range(1,q+1):
  n={v for u in F for v in near(u) if v not in H}
  H|=F|n
  no={}
  for u in n:
   pp=[z for z in near(u) if z in F]
   if len(pp)==1:no[u]=o[pp[0]]
  o=no;F=set(no)
  if i in (2,4,8,16,q//4,q//2,q):
   print(i,sorted({k for k in groups(set(o.values()),q) if k[0]<2*t//q and sum(k)<3*t//q}))
if __name__=='__main__':
 b=actual(1024)
 for q in (256,128,64,32):print(q);live(b,1024-q,q)
