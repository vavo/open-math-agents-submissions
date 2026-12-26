from pathlib import Path
from hashlib import sha256
def receipt(letter,src):
    r=Path('receipt'+letter).read_text().splitlines()
    assert r[-2]=='EXIT 0'
    assert r[1].split()[0]==sha256(Path(src+'.cpp').read_bytes()).hexdigest()
    return r[2:-2]
a=receipt('D','layers')
b=receipt('L','relax')
expected=[p for p in range(503,1022) if all(p%d for d in range(2,p))]
assert expected[0]==503 and len(expected)==77
bykey={}
for l in a[1:]:
    if l.startswith('summary'):continue
    d,p,f,h,first,last,m=map(int,l.split())
    bykey[d,p]=f,h,first,last,m
    assert bool(first)==(last>p**3)
    if d:
        u,v,_,w,k=bykey[d-1,p]
        assert u<=f<=h<=v and last<=w and m<=k
for d in range(4):
    count=sum(bool(bykey[d,p][2]) for p in expected)
    assert count==[77,77,64,0][d] and f'summary {d} {count}' in a
    print(d,count,max((bykey[d,p][3]/p**3,p) for p in expected))
for l in b[:3]:
    d,n,f,chosen,_,_,_,_=map(int,l.split())
    assert bykey[d+1,997][0]==f and n==bykey[0,997][1]
for l in receipt('Q','rows')[1:]:
    if l.startswith('end '):continue
    p,slots,ext,di,ve,he,vo,ho,_,_,last,_=map(int,l.split())
    if p in expected:
        assert bykey[0,p][1]==ve+vo
        f,h,_,u,_=bykey[3,p]
        assert f<=he+ho<=h and last<=u
