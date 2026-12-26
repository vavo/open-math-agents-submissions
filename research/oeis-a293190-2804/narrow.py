from math import gcd
a,b=8158**3,736844**2
z0=542939080335
for z in range(a,b+1):
 n=2*z*z-1
 if z==z0: continue
 d=n-1
 while d%2==0:d//=2
 assert pow(2,d,n)!=1
 while d<n-1:
  assert pow(2,d,n)!=n-1
  d*=2
print('All 24 others fail the necessary strong prime condition to base 2')
