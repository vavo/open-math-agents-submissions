import sys,itertools as it
from collections import Counter
def paf(v):
 return [sum(x*y for x,y in zip(v,v[k:]+v[:k])) for k in range(12)]
def rows(a,kind):
 # Z/5, encode bit positions in 0,1,2,3,4 order
 m=[[0],[1],[18,12],[19,13],[30],[31]]
 if kind==2 and a[0] in (2,3):return
 for r in it.product(*(m[j] for j in a[:23 if not kind else 12])):
  if kind==2:r=r+tuple({18:12,12:18,19:13,13:19}.get(x,x) for x in r[:0:-1])
  if kind==3:r=r+r[:0:-1]
  yield r
def keys(row):
 v=[sum((x>>i)&1 for x in row) for i in range(5)]
 return (sum(x*x for x in v),sum(x*y for x,y in zip(v,v[1:]+v[:1])))
def pairs(f):
 for l in open(f):
  if not l.startswith('pair '):continue
  _,q,x,y=l.split()
  a,b=[[int(t) for t in s] for s in (x,y)]
  assert [sum(w) for w in [a,b]]==[57,57] and a[1:]==a[:0:-1]
  assert [i+j for i,j in zip(paf([2*t-5 for t in a]),paf([2*t-5 for t in b]))]==[222]+[-10]*11
  yield a,b
if __name__=='__main__':
 for a,b in pairs(sys.argv[1]):
  print(a[0], [sum(x in (2,3) for x in v) for v in (a,b)])
  for kind in (2,3):
   ax=Counter(keys(row) for row in rows(a,kind))
   print(kind,len(ax),sum(ax.values()), sorted(ax.items())[:6])
