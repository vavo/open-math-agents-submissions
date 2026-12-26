from fractions import Fraction as F
from math import lcm
def rational(x):
 a,b=min((((x*j+32760)%65521-32760,j) for j in range(1,182)),key=lambda t:max(abs(t[0]),t[1]))
 return F(a,b)
def mul(x,y):
 r=[F(0)]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):r[i+j]+=a*b
 return r
def ev(x,t):return sum(a*t**j for j,a in enumerate(x))
def get(s,a,b,p,q,c,r,d):
 y=[r,q,p,0,s*s];z=[d,c,b,a]
 f=mul(mul(y,y),y)
 for j,m in enumerate(mul(mul(z,z),z)):f[j]+=m
 x=[F(0)]*6+[F(s**3)]
 for j in reversed(range(6)):x[j]=(f[6+j]-mul(x,x)[6+j])/(2*x[6])
 res=[v-t for v,t in zip(f,mul(x,x))]
 if any(res[2:]):return
 print(*[[str(w) for w in v] for v in (y,z,x,res[:2])])
 if not res[1]:return
 D=lcm(*[v.denominator for v in y+z+x])
 if D<=20000:
  good=[i for i in range(D) if all(ev(w,i).denominator==1 for w in [x,y,z])]
  print('den',D,'integral',len(good),good[:10])
for row in open('receiptR'):
 if row.startswith('hit'):
  args=list(map(int,row.split()[1:]))
  get(*args[:6],*map(rational,args[6:]))
