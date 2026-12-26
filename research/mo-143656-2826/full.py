from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
rows=[(0,i,i,i) for i in range(4)]
fill=[[] for _ in range(6)]
for j in range(12):
 i=j%4
 rows.append((1+j,i,(i+1)%4,3+j//4))
 for l in range(3):
  r=4+12*l+j
  rows.append((1+j,r,r,l))
  for h in range(3):
   a=13+18*l+3*(j%6)+(h-j//6)%3
   rows.append((a,r,4+12*l+(j+1)%12,3+h))
  if j<6:
   for u in range(3):
    for w in (1,2):fill[(l+w)%3].append(13+18*l+3*j+u)
for j in range(54):
 for h in range(3):fill[h+3].append(67+j)
 fill[j%3].append(67+j)
for h,group in enumerate(fill):
 assert len(group)==54
 for j,a in enumerate(group):
  r=40+3*((j+19*(h//3))%27)
  rows.append((a,r+(h+1+j//27)%3,r+(h+2-j//27)%3,h))
t=[r[:3] for r in rows]
assert len(t)==484==len(set(t))
assert all(Counter(x)=={i:4 for i in range(121)} for x in zip(*t))
adj=[{j for j,y in enumerate(t) if i!=j and any(a==b for a,b in zip(x,y))} for i,x in enumerate(t)]
c=[r[3] for r in rows]
c[3]=6
assert all(c[i]!=c[j] for i in range(484) for j in adj[i])
assert all({c[j] for j in adj[i] if j>=4}==set(range(6))-{c[i]} for i in range(4,484))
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
ports=[[j for j in range(4,484) if t[j][1]==i] for i in range(4)]
ex=[-1 if i<4 or t[i][1]<4 else x for i,x in enumerate(c)]
for l in range(3):
 for h in range(3,6):
  cc={v:min(z) for z in comps(ex,l,h) for v in z}
  labs=[[cc[next(v for v in adj[j] if ex[v]==l)] for j in g] for g in ports]
  assert len(set(sum(labs,[])))==1
  print(l,h,labs[0][0])
print('all connected',flush=True)
def solve(colors):
 if 6 not in colors:return colors
 v=max((i for i,x in enumerate(colors) if x==6),key=lambda i:(len({colors[j] for j in adj[i]}-{6}),len(adj[i])))
 for a in sorted(set(range(6))-{colors[j] for j in adj[v]}):
  r=solve(colors[:v]+[a]+colors[v+1:])
  if r:return r
q=solve([6]*484)
assert q and all(q[i]!=q[j] for i in range(484) for j in adj[i])
print('full colors',''.join(map(str,q)))
Path('fullrows').write_text(''.join(' '.join(map(str,(*t[i],v,q[i])))+'\n' for i,v in enumerate(c)))
