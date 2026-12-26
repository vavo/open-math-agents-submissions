from family import *
from comps import *
def trial(b,t,q):
 F,H=get(b,t)
 R={z for z in F if z[0]==2*t or sum(z)==3*t}
 def run(F,H):
  for i in range(1,q+1):
   C={v for u in F for v in near(u) if v not in H}
   H.update(F|C)
   F={v for v in C if sum(u in F for u in near(v))==1}
   yield F
 last=0
 for i,(A,B) in enumerate(zip(run(F,H.copy()),run(R,H.copy())),1):
  if A!=B:last=i
  if i==q//2:print(q,t//q,last,len(A^B),end=' ')
 print(last,len(A^B))
if __name__=='__main__':
 b=actual(512)
 for q in (128,64,32,16,8,4,2):trial(b,512-q,q)
