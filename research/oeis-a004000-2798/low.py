from explore import *
from itertools import combinations_with_replacement
for n in [12,24,64]:
 for t in combinations_with_replacement('1234',n):
  x=''.join(t);y=rats(x);z=rats(y)
  if max(z)>'4' or min(y)>='5':continue
  if max(x)<='3' and min(x)=='1' and max(x)!='1':
   assert max(z)=='1' or z.count('1')>=4*x.count('1'),(name(x),name(y),name(z))
  if max(x)!='1':
   assert min(z)=='1' and max(z)<='3',(x,y,z)
 print(n)
