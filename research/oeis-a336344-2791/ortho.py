from residual import *
def branches(M,r,b):
 miss=set(range(b));l=[]
 for w,u,p,a in sorted(forms(M*b)):
  g=math.gcd(w,M)
  if (r*u+a)%math.gcd(g,p):continue
  q=w//g
  for i in range(q):
   n=(r+M*i)%w+3*w
   k,x=divmod(n*u+a,p)
   if x or k>n or math.gcd(n,k)!=1 or D(n,k):continue
   new=miss.intersection(range(i,b,q))
   if not new: continue
   miss-=new;l.append((w,n-3*w,u,p,a,i,q))
 return miss,l
if __name__=='__main__':
 for b in [8,64,512,27,81,243,729,125,343,1331,2197,4913,6859]:
  miss,l=branches(186624,121794,b)
  print(b,len(miss),len(l),round(len(miss)/b,3),flush=True)
  if b==27:print(l,flush=True)
