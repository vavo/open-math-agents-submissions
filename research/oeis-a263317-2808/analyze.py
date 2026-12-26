from seeds import generate,prime_factors
from collections import Counter,defaultdict
import sys
from math import prod
B=int(sys.argv[1])
cols={(p,e):v for p,e,v in generate(B)}
bases={p for p,e in cols}
hits=Counter(q for c in cols.values() for q in c)
seed={3}|bases|{p for p in hits if p%3==1 or hits[p]>=2}
for q in list(seed):
    if q%3==2:seed.update(prime_factors(q*q+q+1))
out='\n'.join(open('receiptM').read().splitlines()[2:-2])
seen=set()
for line in out.splitlines():
    p,*v=map(int,line.split())
    assert p not in seen and prod(v)==p*p+p+1
    seen.add(p)
    cols[p,1]=v
assert seed<=seen and all(q in seen for (p,e),v in cols.items() if e==1 for q in v if q<p)
rows=defaultdict(dict)
for (p,e),v in cols.items():
    assert prod(v)*(p-1)==p**(2*e+1)-1
    rows[p][p,e]=-2*e
    for q,k in Counter(v).items():rows[q][p,e]=k
print('higher',len(cols)-len(seen),'seeds',len(seed),'closure',len(seen),'largest',max(seen),'rows',len(rows),'columns',len(cols))
live=set(cols)
while True:
    remove=set()
    for row in rows.values():
        keep={k:abs(v) for k,v in row.items() if k in live}
        if not keep:continue
        high=max(keep,key=keep.get)
        if 2*keep[high]>sum(keep.values()):remove.add(high)
    if not remove:break
    live-=remove
    print('forced',len(remove),'remain',len(live))
for k in sorted(live):print(k,cols[k])
assert not live
