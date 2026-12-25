from collections import defaultdict
from math import comb
from skew import jump
def step(d):
    u=defaultdict(int)
    for (i,j),n in d.items():
        for x,y in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if min(x,y)>=0:u[x,y]+=n
    return u
g={(0,0):1}
h={(1,0):1,(0,1):-1}
for i in range(62):
    g=step(g);h=step(h)
g=step(g)
g2=step(step(g));h2=step(step(h))
c=[(63-i,i) for i in range(27)]+[(35,28)]
s=[1]*27+[-1]
assert sum(a*g[v]*h[v] for a,v in zip(s,c))==0
aim=sum(a*(g[v]*h2[v]+g2[v]*h[v]) for a,v in zip(s,c))
assert aim==sum(a*jump(63,v[1]) for a,v in zip(s,c))
g=step(g);h=step(h)
w=sorted([g[64-i,i]*h[64-i,i] for i in range(32)])
assert w==sorted([comb(63,i)**2-(comb(63,i-1)**2 if i else 0) for i in range(32)])
def solve(w,t):
    if not w:return t==0
    if abs(t)>sum(w):return False
    return any(solve(w[:-1],t-i*w[-1]) for i in (-1,0,1))
assert not solve(w,aim)
print('radius 63 cross-check passed',aim)
