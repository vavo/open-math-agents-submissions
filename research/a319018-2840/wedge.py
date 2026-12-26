from comps import *
mask=[1401,750,1937,1774]
tip=[2037,2046,2045,2042,2036,2024,2000,1952,1856,1664,1280,512,1024]
def old(d,x,y):
 if x>2*d or x+y>3*d:return False
 if x>=2*d-8:
  m=mask[y%4] if y<d-2 else tip[y-d+2]
  return bool(m>>(2*d-x)&1)
 return x+y!=3*d-1
def run(d):
 F={(2*d,d)}
 H=set()
 for s in range(1,d+1):
  C={z for u in F for z in near(u) if z not in H and not old(d,*z)}
  H.update(F|C)
  F={u for u in C if sum(z in F for z in near(u))==1}
  yield F
if __name__=='__main__':
 b=actual(512)
 for d in (16,32,64,128,256):
  hist=[set()for _ in range(d)]
  for z,t in b.items():
   if 0<t-d<d:hist[t-d].add(z)
  for s,F in enumerate(run(d),1):
   diff=F^(hist[s] if s<d else {(4*d,2*d)})
   if diff:print('mismatch',d,s,sorted(diff)[:10]);break
  else:print('matches',d)
