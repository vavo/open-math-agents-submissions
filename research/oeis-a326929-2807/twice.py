from itertools import combinations_with_replacement,product
from functools import cache
from math import prod
import sys
bound=int(sys.argv[1])
limit=int(sys.argv[2])
Ds=[2**i for i in range((limit+2).bit_length()+2)]
@cache
def pack(n):
    return int.from_bytes(b''.join(int(x).to_bytes(2,'big') for x in str(n)),'big')
@cache
def advance(f,start,r,d,cap):
    place=10**d
    a=list(f)+[1]*min(4,r-len(f))
    live=[i for i,x in enumerate(a) if x>0]
    out=set()
    for k in range(5):
        for I in combinations_with_replacement(live,k):
            b=a.copy()
            for i in I:b[i]+=place
            can=tuple(sorted(x for x in b if x!=1))
            t=1
            for x in can:
                t=t*pack(abs(x))%65536**(d+1)
                if max(t.to_bytes(2*(d+1),'big'))>cap:break
            else:
                t=start*t%65536**(d+1)
                if max(t.to_bytes(2*(d+1),"big"))>4:continue
                h=int(''.join(map(str,t.to_bytes(2*(d+1),'little')[::2])))
                ends=[i for i,x in enumerate(can) if x>=place and
                    (d%2==0 or x==11) and str(x)==str(x)[::-1] and x%3]
                for mask in product([0,1],repeat=len(ends)):
                    z=list(can)
                    for i,stop in zip(ends,mask):
                        if stop:z[i]*=-1
                    if len(set(x for x in z if x<0))!=sum(x<0 for x in z):continue
                    out.add((tuple(sorted(z)),h))
    return out

def solve(rep,lead,r):
    factors=[(10**s+1,e) for s,e in rep]
    const=3
    divisor=2*2**r
    odd=1
    residue=3
    start=1
    for p,e in factors:
        start*=pack(p)**e
        sig=sum(p**i for i in range(e+1))
        if e==2:
            residue*=sig;odd*=3
        else:
            assert sig%4==0
            residue*=sig//4
        divisor*=e+1
        if p<10**(limit+1):
            const*=sig
            divisor*=p**e
    states=[{1:(),3:(3,),-3:(-3,)}[lead]]
    for d in range(1,limit+1):
        B=10**d
        new=set()
        z0=start%65536**(d+1)
        if max(z0.to_bytes(2*(d+1),'big'))>4:return d
        for f in states:
            for z,h in advance(f,z0,r,d,4//prod(e for p,e in factors)):
                if any(-p in z for p,e in factors):continue
                a=residue*pow(odd,-1,B)*prod((abs(p)+1)//2 for p in z)%B
                if a%2:continue
                q=const*prod(1-p for p in z if p<0)
                v=divisor*prod(-p for p in z if p<0)
                scale=10**max(0,len(str(B*v))-len(str(q*h)))
                if q*h*scale < B*v:scale*=10
                for low in [a//2,(a+B)//2]:
                    if low%10==0:continue
                    L=int(str(low).zfill(d)[::-1])
                    for w in (scale,scale//10):
                        if q*h*w<10*v*(L+1) and q*(9*h+4)*w*(B//10)>=(9*B-8)*v*L:
                            new.add(z)
        states=new
        if not states:return d
    print('left',rep,lead,r,len(states),next(iter(states)),flush=True)
    return 0
for rep in [()]+[((i,e),) for i in Ds[:-1] for e in [2,3]]+[((i,2),(j,2)) for i in Ds for j in Ds if i<j]:
    for lead in ([1,3,-3] if not rep else [1]):
        base=0 if rep else 2
        print('group',rep,lead,[solve(rep,lead,r) for r in range(base,bound+1)],flush=True)
