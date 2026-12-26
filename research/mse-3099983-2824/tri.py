from small import enum
from math import isqrt,gcd,lcm
from fractions import Fraction as F
def triples(n):
 for a,b in enum(n):
  y=2*a*a*isqrt((a*a+b*b)//2)
  x=a*a
  k=F(3*x*x+2*x*(x+b*b)+x*b*b,2*y)
  w=k*k-x-b*b-2*x
  if w==x:continue
  h=-k-2*y/(w-x)
  r=h*h-x-b*b-x-w
  if r<=0:continue
  u=isqrt(r.numerator);v=isqrt(r.denominator)
  assert u*u==r.numerator and v*v==r.denominator
  t=tuple(sorted((a*v,b*v,u)))
  if len(set(t))==3:yield t
if __name__=='__main__':
 for t in triples(8):print(t)
