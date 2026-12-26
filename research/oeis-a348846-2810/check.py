from pathlib import Path
from hashlib import sha256
from math import isqrt
def read(code, job):
    r=Path('receipt'+job).read_text().splitlines()
    assert r[-2]=='EXIT 0' and r[1].split()[0]==sha256(Path(code+'.cpp').read_bytes()).hexdigest()
    return r[2:-2]
r=read('samples','B')
assert [l for l in r if not l.startswith('sample ')]==read('rows','Q')
assert not any(l.startswith('COUNTER') for l in r)
N=1009**3
primes=[]
for n in range(2,isqrt(N)+1):
    if all(n%p for p in primes if p*p<=n):primes.append(n)
data=[]
for l in r:
    if not l.startswith('sample '):continue
    p,cap,x,h,d=map(int,l.split()[1:])
    assert p*p<=cap<=N//p and cap**5<=p**12
    assert cap==N//p or (cap+1)**5>p**12
    assert p*p<=x<=cap and 0<=h<=d
    count=sum((x-1)//q-q//p for q in primes if x<p*q and q*q<p*x)
    assert d==count,(p,d,count)
    data.append((p,h,d,x,cap))
assert [v[0] for v in data]==[p for p in primes if 3<=p<=1009][::-1]
print('horizons',sum(c-p*p+1 for p,h,d,x,c in data))
print('below threshold',[(p,h,d,x) for p,h,d,x,c in data if 10000*h<4021*d])
print('lowest fractions', sorted((h/d,p,h,d,x) for p,h,d,x,c in data if d)[:8])
