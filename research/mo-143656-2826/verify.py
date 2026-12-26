from itertools import combinations
from collections import Counter
ext=[tuple(map(int,l.split())) for l in open('ext')]
t=[(0,i,i) for i in range(4)]+[x[:3] for x in ext]
assert len(set(t))==len(t)==40 and all(Counter(x)=={i:4 for i in range(10)} for x in zip(*t))
adj=[{j for j,y in enumerate(t) if i!=j and any(a==b for a,b in zip(x,y))} for i,x in enumerate(t)]
c=[0,1,2,6]+[x[3] for x in ext]
assert all(c[i]!=c[j] for i in range(40) for j in adj[i])
assert all({c[j] for j in adj[i] if j>=4}==set(range(6))-{c[i]} for i in range(4,40))
for i in range(4):
 assert Counter(c[j] for j in adj[i] if j>=4)=={3:2,4:2,5:2}
def solve(colors):
 if 6 not in colors:return colors
 v=max((i for i,x in enumerate(colors) if x==6),key=lambda i:(len({colors[j] for j in adj[i]}-{6}),len(adj[i])))
 for a in sorted(set(range(6))-{colors[j] for j in adj[v]}):
  r=solve(colors[:v]+[a]+colors[v+1:])
  if r:return r
q=solve([6]*40)
assert q and all(q[i]!=q[j] for i in range(40) for j in adj[i])
print('proper',q)
for a,b in combinations(range(6),2):
 left={i for i,x in enumerate(c) if x in (a,b)}
 while left:
  z={min(left)}
  while True:
   w=z|{j for i in z for j in adj[i] if j in left}
   if w==z:break
   z=w
  left-=z
  new=[a+b-x if i in z else x for i,x in enumerate(c)]
  free=set(range(6))-{new[j] for j in adj[3]}
  if free:print('free',a,b,sorted(z),free)
