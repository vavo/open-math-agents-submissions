from curves import *
from fractions import Fraction as F
from collections import defaultdict,Counter
def square(x):
 return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def add(a,b):
 if not a:return b
 if not b:return a
 x,y=a;u,v=b
 if x==u:
  if y!=v or not y:return None
  m=(3*x*x+2*B*x+C)/(2*y)
 else:m=(y-v)/(x-u)
 t=m*m-B-x-u
 return t,m*(x-t)-y
def table(a):
 t=[None]*9
 for i in range(1,5):
  q=t[4+i]=add(t[3+i],a)
  if q:t[4-i]=(q[0],-q[1])
 return t
counts=Counter()
surv=defaultdict(list)
for line in open("kept"):
 i,j,*v=map(int,line.split())
 surv[i,j].append(v)
out=open('extra','w')
for i,j,a,b,d in data():
 A=prod(d[:3])
 B=d[0]*d[1]+d[1]*d[2]+d[2]*d[0]
 C=A*sum(d[:3])
 gen=[table((F(0),F(A)))]
 for x in a:
  r=[isqrt(x+y) for y in b]
  gen.append(table((F(A,r[0]**2),F(A*prod(r[1:4]),r[0]**3))))
 fresh=set()
 for v in surv[i,j]:
  q=None
  for t,k in zip(gen,v):q=add(q,t[4+k])
  if not q:counts['infinity']+=1;continue
  if not q[0]:counts['zero']+=1;continue
  x=A/q[0]-b[0]
  if x in a:counts['repeat']+=1;continue
  if all(square(x+y) for y in b[:4]):fresh.add(x)
  else:counts['false']+=1
 if all(square(y-b[0]) for y in b[:4]):fresh.add(F(-b[0]))
 for x in sorted(fresh):
  counts['new4']+=1
  print(i,j,x,file=out)
  if square(x+b[-1]):print('SOLVED',i,j,x)
print(counts)
