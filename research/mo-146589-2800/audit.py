from pathlib import Path
import hashlib,collections
for j,name in enumerate(['short.py','powers.cpp'],1):
    t=Path('receipt'+str(j)).read_text()
    assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==t.splitlines()[1].split()[0]
    assert 'EXIT 0' in t and Path('job'+str(j)).read_text().strip() in t
    if j==1:
        assert '1999998, 395877, 35277, 0, 0, 0, 0' in t and 'SQUARE' not in t
def evaluate(n):
    phi=n;sig=1;p=2
    while n>1:
        if p*p>n:p=n
        if n%p==0:
            phi=phi//p*(p-1)
            v=1
            while n%p==0:
                n//=p
                v=v*p+1
            sig*=v
        p+=1 if p==2 else 2
    return phi,sig
rows=[list(map(int,l.split()[-4:])) for l in t.splitlines() if l.startswith('check ')]
assert len(rows)==len(set(map(tuple,rows)))==300
print(collections.Counter((p,e) for r,b,p,e in rows))
closest=[]
for r,b,p,e in rows:
    n=b*r*r*p**e
    f,S=evaluate(n)
    assert (n*f-2)%((p**(e+1)-1)//(p-1))==0
    c=(n*f-2)%S
    if c==0: print('WITNESS',n,r,b,p,e)
    closest.append((min(c,S-c),n,S,c))
print(len(closest), min(closest))
