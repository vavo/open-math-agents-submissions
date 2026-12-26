import json
from itertools import combinations,product
from fractions import Fraction as F
def test(p,v,R):
 n=len(p)
 for dx,dy in {(b-u,a-t) for (a,b),(t,u) in combinations(p,2)}:
  q=[x*dx-y*dy for x,y in p]
  for k in range(-R,R+1):
   t=[F(k,7)*(x*dy+y*dx)+h for (x,y),h in zip(p,v)]
   for z in [1,-1]:
    I=sorted(set(q),reverse=z==-1)
    top=[max(t[i]+v[n+i] for i in range(n) if q[i]==a) for a in I]
    bot=[min(t[i]-v[n+i] for i in range(n) if q[i]==a) for a in I]
    d=[(top[j+1]-bot[j])/abs(a-b) for j,(a,b) in enumerate(zip(I,I[1:]))]
    if d.count(max(d))%2:return dx,dy,k,z,I,d
if __name__=='__main__':
 p=json.load(open('grids'))[3]
 print(test(p,[0]*14+[2,2,1,1,1,0,1,1,0,1,1,1,2,2],12))
