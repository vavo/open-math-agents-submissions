from fractions import Fraction as Q
x=[0,1]; m=[Q(1)]; p=[];e=Q(1)
for n in range(2,121):
 x.append(-x[n//2] if n%2==0 else x[n//3] if n%3==0 else 0)
 m.append((Q(x[n],n)-(Q(x[n-2],n-2) if n>2 else 0))/2)
 d=m[-1]-sum(a*b for a,b in zip(p,m[-2::-1]));c=d/e
 if abs(c)>=1:
  v=[Q(1)]+[c*b-a for a,b in zip(p,p[::-1])]+[-c]
  def quadratic(z):
   return sum(m[abs(i-j)]*a*b for i,a in enumerate(z) for j,b in enumerate(z))
  for scale in range(1,500):
   z=[round(scale*y) for y in v]
   if quadratic(z)<0:
    print(n,z,quadratic(z))
    break
  break
 p=[a-c*b for a,b in zip(p,p[::-1])]+[c]
 e*=1-c*c
