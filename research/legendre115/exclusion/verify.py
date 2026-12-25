"""Verify orbit enumeration output with Lucas, determinant and polynomial certificates."""
from pathlib import Path
from math import prod,gcd
from functools import lru_cache
from collections import Counter
import sys
if not __debug__: raise RuntimeError('Run without -O')
def det(a):
 prev=1
 for k in range(len(a)-1):
  if a[k][k]==0:
   i=next(t for t in range(k+1,len(a)) if a[t][k])
   a[k],a[i]=a[i],a[k]
  d=a[k][k]
  for i in range(k+1,len(a)):
   for j in range(k+1,len(a)):
    a[i][j]=(d*a[i][j]-a[i][k]*a[k][j])//prev
  prev=d
 return abs(a[-1][-1])
def factors(n,args):
 f={int(p):int(m) for p,m in (v.split(':') for v in args)}
 assert all(p in primes and m>0 for p,m in f.items())
 assert prod(p**m for p,m in f.items())==n
 return f
primes={2}
F={};G={}
for l in open('certificate.txt'):
 label,*args=l.split()
 if label=='prime':
  n,a=map(int,args[:2])
  f=factors(n-1,args[2:])
  assert n>2 and pow(a,n-1,n)==1
  assert all(gcd(n,pow(a,(n-1)//p,n)-1)==1 for p in f)
  primes.add(n)
 elif label=='factorization':
  n=int(args[0]);F[n]=factors(n,args[1:])
  assert all(p%23 in [1,22] for p in F[n])
 else:
  p,t,*g=map(int,args)
  assert label=='gen' and len(g)==22 and p in primes and p%23==1
  assert pow(t,23,p**3)==1 and t%p!=1
  assert sum(u*pow(t,j,p**3) for j,u in enumerate(g))%p**3==0
  g.append(0)
  assert det([[g[(i-j)%23]-g[(22-j)%23] for j in range(22)] for i in range(22)])==p**3
  G[p]=t,g
print('Verified',len(primes),'primes,',len(F),'factorizations and',len(G),'generators.')
def realnorm(b):
 def eff(i,j):return b[abs(i-j)] + (b[min(i+j,23-i-j)] if j else 0)
 return det([[eff(i,j)-eff(11,j) for j in range(11)] for i in range(11)])
def polys(x):
 a=[int(j) for j in x]
 a+=a[:0:-1]
 b=[58*(k==0)-sum(r*s for r,s in zip(a,a[k:]+a[:k])) for k in range(23)]
 def eff(i,j):
  return b[i] if j==0 else b[(i-j)%23]+b[(i+j)%23]
 n=det([[eff(i,j)-eff(11,j) for j in range(11)] for i in range(11)])
 assert n>0
 return a,b,n
def construct(half,mode,m):
 a=list(map(int,half));a+=a[:0:-1]
 masks=[[0],[1],[12,18],[13,19],[30],[31]]
 r=[]
 for i in a[:12]:
  opts=masks[i]
  r.append(opts[m%len(opts)])
  m//=len(opts)
 r=r+[({18:12,12:18,19:13,13:19}.get(x,x) if mode==2 else x) for x in r[:0:-1]]
 return r
def sig(r,d):
 return [sum((u&(((v<<d)|(v>>(5-d)))&31)).bit_count() for u,v in zip(r,r[j:]+r[:j])) for j in range(12)]
one=(1,)+(0,)*22
def mul(a,b):
 w=[0]*23
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):w[(i+j)%23]+=x*y
 return tuple((v-w[-1])%5 for v in w)
def power(a,d):
 r=one
 while d:
  if d&1:r=mul(r,a)
  d>>=1
  if d:a=mul(a,a)
 return r
def bar(x):return x[:1]+x[:0:-1]
@lru_cache(None)
def gen(p,i):
 t,g=G[p]
 u=[g[(i*j)%23] for j in range(23)]
 assert sum(h*pow(t,i*j,p**3) for j,h in enumerate(u))%p**3==0
 r=power(tuple(h%5 for h in u),46*(5**11-1))
 assert mul(r,bar(r))==one
 return r
def opt(c,n,kind):
 # Y: valuations (2v-e)*2, R: valuations v-e (H2 doubles e)
 vals={one}
 for p,e in F[n].items():
  if p%23==22:
   if kind==0 and e%2:return set()
   continue
  assert p%23==1
  if p not in G:return None
  t,_=G[p]
  total=0
  for i in range(1,12):
   m=0
   for k in range(1,e+1):
    mod=p**k
    root=pow(t%p,i*p**(k-1),mod)
    if sum(b*pow(root,j,mod) for j,b in enumerate(c))%mod:break
    m+=1
   if not m:continue
   total+=m;r=gen(p,i)
   if kind==0:terms=range(-2*m,2*m+1,4)
   else:terms=range(-kind*m,kind*m+1)
   a={power(r if j>=0 else bar(r),abs(j)) for j in terms}
   vals={mul(x,y) for x in vals for y in a}
  assert total==e
 return vals
def conv(s,t):
 a=s+s[:0:-1];b=t+t[:0:-1]
 return [sum(v*h for v,h in zip(a,b[j:]+b[:j])) for j in range(12)]
@lru_cache(None)
def yopt(x):
 a,b,n=polys(x)
 return opt(b,n,0)
def check(mode,x,m):
 y=yopt(x)
 if y is None:return 'missing'
 if not y:return 'inert'
 r=construct(x,mode,m)
 c,t,u=[sig(r,d) for d in range(3)]
 d=[58*(i==0)-v+k for i,(v,k) in enumerate(zip(c,u))]
 if mode==2:
  assert t==u
  f=d
 else:
  h=[j-k for j,k in zip(t,u)]
  f=[a+b-v for a,b,v in zip(conv(d,d),conv(d,h),conv(h,h))]
 z=opt(f+f[:0:-1],realnorm(f),2 if mode==2 else 1)
 if z is None:return 'missing'
 return 'pass' if y&z else 'out'

counts=Counter()
for line in open(sys.argv[1]):
 if not line.startswith('row '):continue
 _,mode,q,x,m=line.split()
 outcome=check(int(mode),x,int(m))
 assert outcome in ('inert','out'),(line,outcome)
 counts[int(mode),outcome]+=1
print(counts)
assert sum(counts.values())==3268
