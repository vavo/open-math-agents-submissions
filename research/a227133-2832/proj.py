from seeds import *
def canon(name):
 out=set()
 for s in open(name):
  S=decode(s.strip())
  assert len(S)==112 and not squares(S)
  out.add(min(map(encode,orbit(S))))
 return out
U=canon('C5')
assert len(U)==426 and U==canon('sl')==canon('all112')
for f in ['wl','next112']:
 assert not open(f).read()
for f in ['pairs','strips','around','wider']:
 print(f,sum(1 for s in open(f)))
