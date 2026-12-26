from itertools import combinations
import hashlib
from collections import Counter
q=open('receiptP').read().splitlines()
assert q[-2]=='EXIT 0' and q[1].split()[0]==hashlib.sha256(open('ports.cpp','rb').read()).hexdigest()
d={int(r.split()[1]):r.split()[3:] for r in q if r.startswith('R ')}
assert set(d)==set(range(48))
def calc(rows):
 t=[tuple(int(x) for x in r[:3]) for r in rows]
 c=[int(r[3]) for r in rows]
 assert len(set(t))==36 and len(c)==36
 adj=[{j for j,y in enumerate(t) if i!=j and any(a==b for a,b in zip(x,y))} for i,x in enumerate(t)]
 assert all(c[i]!=c[j] for i in range(36) for j in adj[i])
 bad=[(i,a) for i in range(36) for a in range(6) if a!=c[i] and a not in {c[j] for j in adj[i]}]
 miss=[]
 for a in range(3):
  for b in range(3,6):
   sets=[]
   for i in range(4):
    z={v for v in range(36) if c[v]==b and i in t[v][1:]}
    assert len(z)==2
    while True:
     w=z|{j for v in z for j in adj[v] if c[j] in (a,b)}
     if w==z:break
     z=w
    sets.append(z)
   miss.extend((a,b,i,j) for i,j in combinations(range(4),2) if not sets[i]&sets[j])
 return bad,miss
if __name__=='__main__':
 print(Counter((len(b),len(m)) for b,m in map(calc,d.values())))
 print(calc(d[0]))
