from griesmer import P,reps
from itertools import combinations
from pathlib import Path
def props(v):
 a=[p for p,n in zip(P,v) for _ in range(n)]
 for I in combinations(range(17),3):
  p,q,r=[a[i] for i in I]
  if sum(p[i]*(q[i-2]*r[i-1]-q[i-1]*r[i-2]) for i in range(3))%3:break
 b=[a[i] for i in I]+[p for i,p in enumerate(a) if i not in I]
 return [''.join(str(p[j])for p in b) for j in range(3)]
Path('rows.txt').write_text(',\n'.join('{"'+'","'.join(props(v))+'"}' for k,v in sorted(reps.items())))
