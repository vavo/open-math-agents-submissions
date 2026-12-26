from fractions import Fraction as F
from math import gcd,lcm
from collections import Counter
import sys
def scale(x,k):return x[0]*k,x[1]*k
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def inv(x):return scale((x[0],-x[1]),F(1,x[0]**2-2*x[1]**2))
def power(x,n):
 p=(1,0)
 if n<0:x=inv(x)
 for _ in range(abs(n)):p=mul(p,x)
 return p
def rgcd(x,y):return F(gcd(x.numerator,y.numerator),lcm(x.denominator,y.denominator))
def check(a,d,c,p,q,e):
 b=F(a,c),F(d,c);w=F(p,q)
 r=mul(power((1,1),e),mul(power(b,2),plus(plus((1,0),b),scale(power(b,2),w))))
 U=(3*w*w-12*w+5)+2*sum(power(b,-4+i)[0]*h for i,h in enumerate([1,-2,3-2*w,6*w-4]))
 for f in (0,1):
  x,y=r if not f else (r[1],r[0]/2)
  G=rgcd(x,y)
  T=G*G*(1+f)*U/4
  if T.denominator==1:
   yield (a,d,c,w,f,G,T)
if __name__=='__main__':
 cand=[tuple(map(int,l.split()[1:])) for l in open(sys.argv[1]) if l.startswith('hit ')]
 for e in (3,):
  ok=[x for a,d,c,p,q in cand for s in (1,-1) for x in check(s*a,s*d,c,p,q,e)]
  print('total',len(ok),Counter(str(x[3]) for x in ok).most_common(12))
  for row in ok[:15]:print(*row)
