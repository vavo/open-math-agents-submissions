from mixed import *
from math import prod
factors={}
for line in open('sp1'):
 if not line.startswith('factors'):continue
 _,n,*fs=line.split()
 f=dict([map(int,t.split(':')) for t in fs])
 assert int(n)==prod(p**m for p,m in f.items())
 factors[int(n)]=f
def classify(n):
 f=factors[n]
 if any(p%5==4 and pow(p,11,23)==22 and m%2 for p,m in f.items()):return 'inert'
 if all(p%5!=1 for p in f):return 'force24'
 if all(p%5==1 and pow(p,11,23)==22 or (p%5==4 and pow(p,11,23)==22) for p in f):return 'force91'
 return 'open'
lookup=candidates()
counts=Counter()
for l in open('found'):
 _,x,y=l.split()
 for n,m,r in lookup[x]:
  counts[classify(n)]+=1
print(counts)
print(Counter(p%115 for f in factors.values() for p in f))
