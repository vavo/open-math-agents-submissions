from collections import Counter
from functools import lru_cache
from math import gcd
import sys
@lru_cache(None)
def factor(x):
    d=2
    while d*d<=x:
        if x%d==0:
            q=d
            while x%(q*d)==0:q*=d
            return ((d,q),)+factor(x//q)
        d=3 if d==2 else d+2
    return ((x,x),) if x>1 else ()
def ok(S,c,j,h):
    res=S.copy()
    for p,q in factor(c+h):
        if p==2:continue
        f=gcd(q,h)
        m,r,E=res.get(p,(1,0,()))
        if (r+j)%min(f,m):return
        if f>m:
            r=(-j)%f;m=f
            if any((r-x)%b==0 for b,x in E):return
        if f<q:
            if f<m:
                if (r+j)%(p*f)==0:return
            else:
                E=E+((p*f,(-j)%(p*f)),)
                if len(E)>=p and len({x for b,x in E if b==p*f and x%f==r})==p:return
        res[p]=(m,r,E)
    return res
def divs(x):
    divisors=[1]
    for p,q in factor(x):
        if p==2:continue
        sets=[];m=p
        while m<=q:
            sets+= [v*m for v in divisors];m*=p
        divisors+=sets
    return divisors
def test(k,delta,steps):
    layer=[(0,{},())]
    for j in range(1,steps+1):
        new=[]
        for cost,S,path in layer:
            c=k*j+cost-delta-1
            assert c>0
            for h in divs(c):
                s=ok(S,c,j,h)
                if s is None:continue
                T=cost+h-1
                R,rem=divmod(2*j+T+1-delta,k-2)
                if not rem and (k*R+delta)%2 and R>0 and all(R%m==r and all(R%b!=x for b,x in E) for m,r,E in s.values()):
                    print("start",j,R,R+j+1,flush=True)
                new.append((T,s,path+((j,h),) if h>1 else path))
                if len(new)>=30000:print("cap",j);return
        layer=new
        if j<14 or j%10==0 or not layer:print("level",j,len(layer),str(layer[0][-1])[:155] if layer else '',flush=True)
        if not layer:return
test(*map(int,sys.argv[1:]))
