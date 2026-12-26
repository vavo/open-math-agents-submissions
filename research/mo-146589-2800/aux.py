from sympy import symbols, Poly, Matrix, factor, lcm, ZZ, gcd
from math import gcd as ig
from functools import reduce
p,q=symbols('p q')
S=p*p+p+1
B=p**4-p**3-1
# At a root of S, 3*q*(q-1)=-2p-4, so g=q^2-q+(2p+4)/3.
g=q*q-q+(2*p+4)/3
def pol(f): return Poly(f,q,p,domain='QQ')
from functools import lru_cache
@lru_cache(None)
def v(i,j,a):
 x=pol(p**i*q**j)
 z=[]
 for m in range(a):
  x,r=x.div(pol(g))
  z.extend(((k,m),val) for k,val in pol(Poly(r.as_expr(),p,domain="QQ[q]").rem(Poly(S**(a-m),p,domain="QQ[q]")).as_expr()).terms() if val)
 return dict(z)
@lru_cache(None)
def h(i,j,b):
 x=pol(p**i*q**j);z=[]
 for m in range(b):
  x,r=x.div(pol(q+1))
  z.extend(((k,-1-m),val) for k,val in pol(Poly(r.as_expr(),p,domain="QQ[q]").rem(Poly(B**(b-m),p,domain="QQ[q]")).as_expr()).terms() if val)
 return dict(z)
def solve(a,b,u,w):
 deg=2*a*w+b*u
 pairs=[(i,j) for j in range(deg//u+1) for i in range((deg-u*j)//w+1) if i*w+j*u<deg]
 rows={}
 for t,(i,j) in enumerate(pairs):
  for k,val in (v(i,j,a)|h(i,j,b)).items(): rows.setdefault(k,[0]*len(pairs))[t]=val
 basis=Matrix(list(rows.values())).nullspace()
 if not basis:return
 print(a,b,u,w,len(pairs),len(basis),flush=True)
 polys=[]
 for r in basis[:6]:
  den=lcm([y.q for y in r]);co=[int(x*den) for x in r]
  P=sum(c*p**i*q**j for (i,j),c in zip(pairs,co))
  print('polynomial',str(factor(P))[:370],flush=True)
  polys.append(P)
 if len(polys)>1:print('common',factor(reduce(gcd,polys)),flush=True)
for u,w in [(1,1),(3,1),(3,2),(5,2),(2,1)]:
 for a in range(1,8):
  for b in range(max(1,round(a*u/(2*w))-1),min(9,round(a*u/(2*w))+2)):
   if (2*a*w+b*u)**2>2*w*u*230 or (2*a*w+b*u)**2<2*w*u*2*(a*a+b*b):continue
   solve(a,b,u,w)
