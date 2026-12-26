import ast
from collections import Counter
from cycles import gen,D
from pathlib import Path
src=Path('receipt1').read_text().splitlines()
assert 'EXIT 0' in src
for n in (10,11,13,14,16,17):
 j=next(i for i,s in enumerate(src) if s.startswith(str(n)+' ') and s.endswith(' 1 0'))
 xs=ast.literal_eval(src[j+1].removeprefix('integer solution '))
 top=[(n,)]+[(i,n-1-i) for i in range(n)]
 inside=[];axis={}
 for k,(kind,x) in xs:
  assert k>0 and (x==(0,) or len(x)>=2 and all(x[1:-1]))
  length=len(x)+sum(x)
  if kind=='pair':
   inside.extend([x,x[::-1]]*k)
  else:
   assert x==x[::-1] and length not in axis and k==1
   axis[length]=x
   inside.append(x)
 assert axis[n][0]==0
 m=n
 while m:
  x=axis.pop(m)
  m=x[len(x)//2] if len(x)%2 else 0
 assert not axis
 assert Counter(sum(x)+len(x) for x in inside)==Counter(b for x in top+inside for b in x if b)
 H=Counter();K=Counter()
 for x in top+inside:
  for i,b in enumerate(x):
   H[sum(x[:i])+i,b]+=1
   K[b,sum(x[i+1:])+len(x)-i-1]+=1
 assert K==H
 print('verified census',n+1,sum(H.values()))
seen=set()
for t in gen(11):
 if t in seen:continue
 u=t;w=0
 while u not in seen:
  seen.add(u)
  w=max(w,len(u))
  u=D(u)
 assert u==t and w>=3
print('size 11 forests visited',len(seen))
