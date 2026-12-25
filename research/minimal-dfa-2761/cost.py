from profiles import *
def bonus(n):
 v=0
 for i in range(2,n+1):
  while n%i==0:v+=i-2;n//=i
 return v
def bounds(A):
 n=len(A);w=0
 for m in range(1,n):
  for T in itertools.combinations(A,m):
   if not unique(T,n):continue
   L=orbit(T,n);r=L[0].bit_count()
   assert r>1
   d=n-len(ker([[x>>j&1 for j in range(n)] for x in L],n))
   if d+bonus(r)>=m:return 'factor'
   if d+r-2>=m:w=1
 return 'group possible' if w else 'none'
if __name__=='__main__':print(collections.Counter(map(bounds,samples())))
