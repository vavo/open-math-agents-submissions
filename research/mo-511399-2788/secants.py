import sys
from math import isqrt
from collections import Counter
from itertools import combinations
def enlarge(abc,xs):
 a,b,c=abc
 A=a*b*c;B=a*b+b*c+a*c;C=a+b+c
 def F(x):return ((A*x+B)*x+C)*x+1
 P=[(x,isqrt(F(x))) for x in [0]+xs]
 assert all(y*y==F(x) for x,y in P)
 out=set(xs)
 def line(h,k,x,z):
  if h%k:return
  t,r=divmod((h//k)**2-B,A)
  t-=x+z
  if r==0 and t>0:
   assert isqrt(F(t))**2==F(t)
   out.add(t)
 for x,y in P:
  line((3*A*x+2*B)*x+C,2*y,x,x)
 for (x,y),(z,w) in combinations(P,2):
  line(y+w,x-z,x,z);line(y-w,x-z,x,z)
 return sorted(out)
if __name__=='__main__':
 stats=Counter()
 with open('expanded','w') as g:
  for line in list(open(sys.argv[1]))+['1 2 53 1 8 12 25 840','1 24 97 1 3 5 26 3480','1 7 22 2 17 23 24']:
   a,b,c,*xs=map(int,line.split())
   if len({a,b,c})<3:continue
   xs=sorted(set(xs))
   ys=enlarge((a,b,c),xs)
   stats[len(xs),len(ys)]+=1
   if len(ys)>len(xs):print(a,b,c,*ys,file=g)
   if len(ys)>=6:print('six',a,b,c,ys,flush=True)
 print(stats)
