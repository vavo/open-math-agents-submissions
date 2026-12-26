from sym import *
from seed2 import tr
from pathlib import Path
from time import monotonic
from collections import Counter
start=monotonic()
stats=Counter()
for idx,t in enumerate(sorted(tr,key=max)):
 vals=graph(t,4)
 stats['vertices']+=len(vals)
 for x in vals:
  assert all(sq(x+2*a*a) for a in t)
 es=list(edges(vals))
 stats['edges']+=len(es)
 if es:print('E',t,len(vals),es,flush=True)
 if idx%100==0:print(idx,stats,flush=True)
print('END',stats,monotonic()-start)
