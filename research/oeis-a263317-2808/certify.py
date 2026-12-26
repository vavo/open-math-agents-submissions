from math import gcd
from pathlib import Path
from hashlib import sha256
rows=Path('receiptM').read_text().splitlines()
assert rows[-2]=='EXIT 0'
assert rows[1].split()[0]==sha256(Path('million.cpp').read_bytes()).hexdigest()
certified={2}
for row in open('lucas'):
    p,a=map(int,row.split())
    assert 2<=a<p and pow(a,p-1,p)==1
    n=p-1
    for q in certified:
        if n%q:continue
        assert gcd(pow(a,(p-1)//q,p)-1,p)==1
        while n%q==0:n//=q
    assert n==1
    certified.add(p)
needed={int(t) for line in rows[2:-2] for t in line.split()}
assert needed<=certified
print('primes',len(needed),'with auxiliaries',len(certified))
