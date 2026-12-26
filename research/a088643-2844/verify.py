from math import isqrt
from pathlib import Path
from itertools import combinations

def prime(n):return n>1 and not any(n%d==0 for d in range(2,isqrt(n)+1))
def row(n,allowed):
 s=[n];u=set(range(1,n))
 while u:
  z=next((y for y in range(n-1,0,-1) if y in u and y+s[-1] in allowed),0)
  if not z:break
  u.remove(z);s.append(z)
 return s,u
p={x for x in range(2,132) if prime(x)}
excluded={41,59,67,71,101,103,107,109,127}
r=list(map(int,Path('obstruction.note').read_text().splitlines()[1].rstrip('.').split()))
assert row(65,p-excluded)==(r,{1,2})
assert all(any(t<q and 5*q<6*t for q in p-excluded) for t in range(26,131))
for k in range(9):
 for omit in combinations(excluded,k):assert not row(65,p-set(omit))[1]
v=set(map(int,Path("receiptP").read_text().splitlines()[3].split()))
assert all(prime(x) for x in v)
assert all(any(t<q and 5*q<6*t for q in v) for t in range(26,1699))
assert row(737,v)[1]=={1,2,3,5,8,14}
print('OK: rows 65 (512 deletion sets) and 737 (worker result)')
