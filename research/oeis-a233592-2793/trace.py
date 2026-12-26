from multiprocessing import Pool
from math import isqrt
depth=15
def count(m):
 data=[[0,0,0,0] for i in range(depth)]
 for d in range(1,2*m+1):
  v=w=m*m
  u=d
  D=m
  k=v+d
  for i in range(1,depth):
   b=2*v//u+1
   if b*(b*u-2*v)>w:b-=1
   assert b*(b*u-2*v)<w<(b+1)*((b+1)*u-2*v)
   assert v*v+u*w==k*D*D and b*u>=v
   if m<10:assert b==(isqrt(k*D*D)+v)//u
   a=data[i]
   a[0]+=1
   if v%D==0:a[1]+=1
   if b*u==2*v:
    a[2]+=1
    q,r=divmod(b*b*u,w)
    if i>=2 and (not r or m<100):print('trace',k,i,b,q,r,flush=True)
    if not r:
     a[3]+=1
     break
   u,v,w,D=w+b*(2*v-b*u),b*(b*u-v),b*b*u,b*D
 return data
if __name__=='__main__':
 T=[[0]*4 for _ in range(depth)]
 with Pool(7) as p:
  for m,data in enumerate(p.imap(count,range(1,2001),chunksize=4),1):
   for i,row in enumerate(data):T[i]=[a+b for a,b in zip(T[i],row)]
   if m%500==0:print('m',m,'runs, integral V, traces, hits',T[1:],flush=True)
