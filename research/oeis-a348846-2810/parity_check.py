import hashlib
from pathlib import Path
r=Path('receiptP').read_text().splitlines()
assert r[-2]=='EXIT 0' and r[1].split()[0]==hashlib.sha256(Path('parity.cpp').read_bytes()).hexdigest()
q={int(l.split()[0]):list(map(int,l.split())) for l in open('receiptQ') if l[0].isdigit()}
assert r[-3]=='-1000000 11 0 1'
ps=[]
for l in r[3:-3]:
    p,n,d,o,e,b,x,m,z=map(int,l.split())
    _,_,_,_,v,s,w,t,*_=q[p]
    assert d+o+e==n==v+w and s+t==d+o and 0<=m<=z
    ps.append((p,d/n,b,x))
assert [r[0] for r in ps]==sorted(set(q)-{3},reverse=True)
print('maximum below-peak fraction at cube',max(ps,key=lambda x:x[1]))
for j in (7,11,17,31,100,500):
    print(j,max((b,p,x) for p,_,b,x in ps if p>=j))
