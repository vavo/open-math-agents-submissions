from collections import Counter
from itertools import permutations,combinations
from pathlib import Path
rows=[(0,i,i,i) for i in range(4)]
for h in range(3):
 for i in range(4):
  a=1+4*h+i
  rows.append((a,i,(i+1)%4,h+3))
  r=4+2*h+i%2
  for l in range(3):
   s=10+3*h+(l-(i%2)-(i//2))%3
   rows.append((a,r,s,l) if i<2 else (a,s,r,l))
 for j in range(2):
  r=4+2*h+j
  rows.append((21 if j==0 and h==2 else 13+j,r,r,h+3))
 for t in range(3):
  s=10+3*h+t
  for w in range(2):rows.append((15+t*2+w,s,s,3+(h+1+w)%3))
 rows.append((13 if h==2 else 21,19+h,19+h,3+h))
 for l in range(3):rows.append((13+3*h+l,19+h,19+h,l))
t=[r[:3] for r in rows]
assert len(t)==88==len(set(t))
assert all(Counter(x)=={i:4 for i in range(22)} for x in zip(*t))
adj=[{j for j,y in enumerate(t) if i!=j and any(a==b for a,b in zip(x,y))} for i,x in enumerate(t)]
c=[r[3] for r in rows]
c[3]=6
assert all(c[i]!=c[j] for i in range(88) for j in adj[i])
assert all({c[j] for j in adj[i] if j>=4}==set(range(6))-{c[i]} for i in range(4,88))
def comps(c,a,b):
 left={i for i,x in enumerate(c) if x in (a,b)}
 while left:
  z={min(left)}
  while True:
   w=z|{j for i in z for j in adj[i] if j in left}
   if w==z:break
   z=w
  left-=z
  yield z
def swaps(c):
 for a,b in combinations(range(6),2):
  for z in comps(c,a,b):
   yield (a,b,z),[a+b-x if i in z else x for i,x in enumerate(c)]
def free(c):
 return set(range(6))-{c[j] for j in adj[c.index(6)]}
total=0
for p in permutations(range(4)):
 v=[c[i] for i in p]+c[4:]
 assert all(Counter(v[j] for j in adj[i] if j>=4)=={3:2,4:2,5:2} for i in range(4))
 for info,u in swaps(v):
  total+=1
  assert not free(u)
print('one swap blocked',total)
def solve(colors):
 if 6 not in colors:return colors
 v=max((i for i,x in enumerate(colors) if x==6),key=lambda i:(len({colors[j] for j in adj[i]}-{6}),len(adj[i])))
 for a in sorted(set(range(6))-{colors[j] for j in adj[v]}):
  r=solve(colors[:v]+[a]+colors[v+1:])
  if r:return r
q=solve([6]*88)
assert q and all(q[i]!=q[j] for i in range(88) for j in adj[i])
print('full colors',''.join(map(str,q)))
Path('relayrows').write_text(''.join(' '.join(map(str,(*t[i],v,q[i])))+'\n' for i,v in enumerate(c)))
for first,u in swaps(c):
 for second,w in swaps(u):
  if free(w):
   print('two switches',first,second,free(w))
   raise SystemExit
print('no two switches')
