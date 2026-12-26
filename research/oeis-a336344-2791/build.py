from ortho import *
def rows(b):
 rev={}
 for r in R:
  base=121794+186624*r
  ms,ls=branches(M,base,b)
  for w,n,u,p,a,i,q in ls:
   key=(w,n)
   if key not in rev:rev[key]=(u,p,a)
 return rev
if __name__=='__main__':
 for b in [8,27,125,343]:
  z=rows(b);print(b,len(z),len(set(z.values())),max(n+3*w for w,n in z),flush=True)
