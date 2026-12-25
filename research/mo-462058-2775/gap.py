from histaxis import observe
from itertools import product
def parity(p,q):
    return sum(1<<j for j in set(p)|set(q) if (p[j]-q[j])%2)
def predict(c,e,a,u,v):
    x=0
    for j in (0,1):
        x^=1<<(2*c+2*j+a[0])
        x^=1<<(2*c+2*j+a[1])
        x^=1<<(2*j+2*e[j]+u[j])
        x^=1<<(2*j+2*e[j]+v[1-j])
    return x
both=((0,0),(0,1),(1,0),(1,1))
checked=0
for c,e,a,u in product((0,1),both,both,both):
 for v in {u,u[::-1]}:
    # e is flipped as well as r. u,v are the pair at r+2 in f,g.
    z=predict(c,e,a,u,v)
    if a[0]!=a[1] and z==0:assert e==(c,c) and u==v and u[0]!=u[1]
    if a[0]==a[1] and u==v and u[0]!=u[1] and z==0:assert e==(1,0)
    checked+=1
print('parity table',checked)
