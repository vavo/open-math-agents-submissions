from pathlib import Path
from math import isqrt,prod
import time
ps=[p for p in range(2027,2999) if all(p%d for d in range(2,isqrt(p)+1))]
def fields(v):
 a,b=v[:4],v[4:]
 y=[prod(isqrt(x+t) for t in b) for x in a]
 assert all(y)
 use=[p for p in ps if len({x%p for x in b})==5 and all(r%p for r in y)][:6]
 assert len(use)==6
 return '{'+','.join('{'+','.join(str(z%p) for z in b+sum(([x,r] for x,r in zip(a,y)),[])).join([str(p)+',',''])+'}' for p in use)+'}'
data='const int inputs[][6][14]={\n'+',\n'.join(fields(list(map(int,l.split()))) for l in open('grids'))+'\n};'
Path('search.cpp').write_text(Path('return.cpp').read_text().replace('#include "data.h"',data))
