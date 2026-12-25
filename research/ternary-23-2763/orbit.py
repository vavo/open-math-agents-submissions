from griesmer import P,L,reps,by
from itertools import permutations
def key(v):
 c=next(x for x in v if x)
 return tuple(c*x%3 for x in v)
def actions():
 for p in P:
  for q in P:
   for r in P:
    det=sum(p[i]*(q[i-2]*r[i-1]-q[i-1]*r[i-2]) for i in range(3))
    if det%3==0:continue
    for b in (1,2):
     for c in (1,2):
      yield [P.index(key([(x*p[i]+b*y*q[i]+c*z*r[i])%3 for i in range(3)])) for x,y,z in P]
orbs={s:set() for s in by}
for i,g in enumerate(actions(),1):
 for s,v in reps.items():orbs[s].add(tuple(v[j] for j in g))
print(i,[len(x) for x in orbs.values()])
assert i==5616 and all(len(orbs[s])==by[s] for s in by)
