from pathlib import Path
from slopes import *
base=Path('growth.cpp').read_text().split('bool creep')[0]
with open('poly.cpp','w') as f:
 f.write(base+'\n#include <vector>\nvector<vector<V>> cycles={\n')
 for n in [3,5,7,9,11,13,15,17]:
  for c in families(n):
   f.write('{'+','.join('{'+','.join(map(str,[n]+[x.count(d) for d in range(1,10)]))+'}' for x in c)+'},\n')
 f.write('};\n'+Path('poly.inc').read_text())
