from itertools import product,permutations
from collections import Counter
from pathlib import Path
from hashlib import sha256
for i,f in [(1,'octets'),(5,'cubefix'),(6,'sixfix')]:
 r=Path(f'receipt{i}').read_text()
 assert sha256(Path(f+'.cpp').read_bytes()).hexdigest() in r and 'EXIT 0' in r
points=[p for p in product(range(6),repeat=3) if sum(p)%2==0]
def lab(p):return [[0,2],[3,1]][p[0]%2][p[1]%2]
def action(i,p):return tuple(t if i==0 or i==j+1 else -t for j,t in enumerate(p))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def times(A,B):
 out=set()
 for a in A:
  for b in B:out.symmetric_difference_update([add(a,action(lab(a),b))])
 return out
def adj(A):
 inv=set()
 for i in range(4):
  rows=[k for k in range(4) if k!=i]
  for cols in permutations([1,2,3]):
   terms=[[action(k,p) for p in A if lab(p)==k^j] for k,j in zip(rows,cols)]
   for a,b,c in product(*terms):inv.symmetric_difference_update([add(add(a,b),c)])
 return inv
def case(j):
 return frozenset(p for k,p in enumerate(points) if (j>>k)&1)
roots={case(int(r.split()[2],16)) for r in open('receipt6') if r.startswith('inspect ')}
assert len(roots)==216
def gardam():
 p=list(product([0,1],[0,1],[0,-1]))
 q=[(-1,-1,0),(1,0,0),(0,-1,1),(0,0,1)]
 r=[(0,0,0),(1,0,0),(0,-1,1),(1,1,1)]
 s=[(0,0,0),(1,0,-1),(-1,0,-1),(0,1,-1),(0,-1,-1)]
 return frozenset(add(b,(2+2*i,2+2*j,2-2*k)) for c,b in zip((p,q,r,s),[(0,0,0),(1,1,0),(0,1,1),(1,0,-1)]) for i,j,k in c)
assert gardam() in roots
def norm(a):
 m=tuple(-min(t) for t in zip(*a))
 return frozenset(add(p,m) for p in a)
def shape(a):
 return tuple(sorted(max(t)-min(t)+1 for t in zip(*a)))
invs=[]
for a in roots:
 b=adj(a)
 assert len(a)==21 and times(a,b)==times(b,a)=={(0,0,0)}
 invs.append(b)
print('exact two-sided',len(invs),'including Gardam Theorem A')
print('supports',Counter(shape(a) for a in roots),'translated shapes',len(set(map(norm,roots))))
print('inverse',Counter((len(b),shape(b)) for b in invs))
