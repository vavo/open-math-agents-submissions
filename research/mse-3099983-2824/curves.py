from math import isqrt, prod
def data():
 for i,line in enumerate(open("grids")):
  raw=list(map(int,line.split()))
  a=raw[:4]
  for j in range(5):
   b=raw[4:]
   b.append(b.pop(j))
   assert min(b[:4])==b[0]
   d=[x-b[0] for x in b[1:]]
   yield i,j,a,b,d
if __name__=='__main__':
 primes=[p for p in range(2003,2600) if all(p%k for k in range(2,isqrt(p)+1))]
 for i,j,a,b,d in data():
  n=0
  for p in primes:
   if len(set(x%p for x in b))<5 or any((x+y)%p==0 for x in a for y in b):continue
   pts=[]
   for x in a:
    r=[isqrt(x+y) for y in b]
    u=pow(r[0],-1,p)
    pts.extend([u*u%p,prod(r[1:4])*u**3%p])
   print(i,j,p,*(x%p for x in d),*pts)
   n+=1
   if n==32:break
  assert n==32
