from histaxis import observe
from math import comb
from itertools import product
def norm(u,v):return abs(u[0]-v[0])+abs(u[1]-v[1])
def oracle(v,ss):
    r=sum(v)
    d=min(norm(v,p) for p in ss)
    if not (comb(r,v[1])%2 and sum(comb(d,abs(p[0]-v[0])) for p in ss if norm(v,p)==d)%2):return None
    return 2*(r+d)
def direct(v,p):
    x=oracle(v,[p])
    if not x:return False
    box=[(i,j) for i in range(4) for j in range(i+1) if (i,j) not in (v,p) and i+j<=2]
    for bits in product((0,1),repeat=len(box)):
        red={u for q,b in zip(box,bits) if b for u in [q,q[::-1]]}
        a=observe(red|{p,v},x);b=observe(red|{p,v[::-1]},x)
        assert a!=b,(v,p,red)
    return True
if __name__=='__main__':
 points=[(i,j) for i in range(1,7) for j in range(i) if i+j<=6]
 print(sum(direct(v,p) for v in points for p in points if p!=v))
