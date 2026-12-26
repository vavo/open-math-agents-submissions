from base import *
def render(t):
 a,b,c,F=pick(t)
 assert len(F)<=30
 u=[a,b,c,len(F)]+[k for p in F.items() for k in p]
 return '{'+','.join(map(str,u))+'}'
data='const I triples[][64]={\n'+',\n'.join(render(t) for t in sorted(tr))+'\n};'
Path('intersect.cpp').write_text(Path('direct.cpp').read_text().replace('#include "triples.h"',data))
