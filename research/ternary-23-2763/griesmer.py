from itertools import product
P=[x for x in product(range(3),repeat=3) if next((i for i in x if i),0)==1]
L=[[i for i,q in enumerate(P) if sum(a*b for a,b in zip(p,q))%3==0] for p in P]
from collections import Counter
by=Counter();reps={}
def rec(x,total,loss):
 if total>17 or total+2*(13-len(x))<17:return
 if len(x)==13:
  sig=tuple(x.count(j) for j in range(3)),tuple(loss.count(j) for j in range(7))
  by[sig]+=1;reps[sig]=x;return
 for v in range(3):
  if any(loss[l]<v for l in L[len(x)]):continue
  m=loss.copy()
  for j in L[len(x)]:m[j]-=v
  rec(x+[v],total+v,m)
rec([],0,[6]*13)
print(sum(by.values()),len(by))
for a,b in sorted(by.items()):print(a,b,reps[a])
