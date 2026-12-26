from itertools import combinations_with_replacement,product
from functools import lru_cache
from math import prod
import sys
@lru_cache(90000)
def pack(n):
    return int.from_bytes(b''.join(int(x).to_bytes(2,'big') for x in str(n)),'big')
@lru_cache(90000)
def advance(f,r,d):
    place=10**d
    a=list(f)+[1]*min(9,r-len(f))
    live=[i for i,x in enumerate(a) if x>0]
    out=set()
    radix=65536**(d+1)
    def extend(pos,left,raw,cap,b):
        if pos==len(live):
            can=tuple(sorted(x for x in b if x!=1))
            h=int(''.join(map(str,raw.to_bytes(2*(d+1),'little')[::2])))
            ends=[i for i,x in enumerate(can) if x>=place and
                (d%2==0 or x==11) and str(x)==str(x)[::-1] and x%3]
            for mask in product([0,1],repeat=len(ends)):
                z=list(can)
                for i,stop in zip(ends,mask):
                    if stop:z[i]*=-1
                if len(set(x for x in z if x<0))!=sum(x<0 for x in z):continue
                out.add((tuple(sorted(z)),h))
            return
        i=live[pos]
        hi=min(left,cap)
        if pos and a[i]==a[live[pos-1]]:hi=min(hi,b[live[pos-1]]//place)
        for u in range(hi+1):
            x=a[i]+u*place
            t=raw*pack(x)%radix
            if max(t.to_bytes(2*(d+1),'big'))>9:break
            extend(pos+1,left-u,t,cap//int(max(str(x))),b+[x])
    fixed=[x for x in a if x<0]
    raw=1;maxima=1
    for x in fixed:
        raw=raw*pack(-x)%radix
        if max(raw.to_bytes(2*(d+1),'big'))>9:return out
        maxima*=int(max(str(-x)))
    extend(0,9,raw,9//maxima,fixed)
    return out
def solve(heads,r,limit):
    states=[tuple(sorted(heads))]
    for d in range(1,limit+1):
        B=10**d
        new=set()
        for f in states:
            for z,h in advance(f,r,d):
                low=prod((abs(p)+1)//2 for p in z)%B
                if low%10==0:continue
                L=int(str(low).zfill(d)[::-1])
                q=prod(1-p for p in z if p<0)
                v=(2**r)*prod(-p for p in z if p<0)
                scale=10**max(0,len(str(B*v))-len(str(q*h)))
                if q*h*scale < B*v:scale*=10
                for w in (scale,scale//10):
                    if q*h*w<10*v*(L+1) and q*(h+1)*w*(B//10)>=(B-1)*v*L:
                        assert len(z)<r or max(z)>0
                        new.add(z)
        states=new
        print(heads,r,d,len(states),sorted(states) if d==9 else None,flush=True)
        if not states:return d
        if len(states)>2500:raise AssertionError
    return 0

for h in [(),(3,),(-3,),(3,3),(-3,3),(-5,),(-7,),(7,),(9,)]:
    if h==(7,):
        assert solve(h,4,9)==0
    else:
        assert solve(h,4,15)>0
    for r in range(5,10):
        assert solve(h,r,28)>0
