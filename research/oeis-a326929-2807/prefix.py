from itertools import combinations_with_replacement,product
from functools import cache
from math import prod
import sys
bound=int(sys.argv[1])
limit=int(sys.argv[2])
@cache
def pack(n):
    return int.from_bytes(bytes(map(int,str(n))),'big')
def advance(f,s,r,d):
    place=10**d
    # Positive entries are unfinished primes. Append up to two new factors.
    a=list(f)+[1]*min(2,r-len(f))
    live=[i for i,x in enumerate(a) if x>0]
    seen=set()
    for k in range(3):
        for I in combinations_with_replacement(live,k):
            b=a.copy()
            for i in I:b[i]+=place
            b=[x for x in b if x!=1]
            can=tuple(sorted(b))
            if can in seen:continue
            seen.add(can)
            t=pack((10**s+1)**2)%256**(d+1) if s else 1
            for x in can:
                t=t*pack(abs(x))%256**(d+1)
                if max(t.to_bytes(d+1,'big'))>2:break
            else:
                h=int(''.join(map(str,t.to_bytes(d+1,'little'))))
                ends=[i for i,x in enumerate(can) if x>=place and x<2*place and
                    (d%2==0 or d==1) and str(x)==str(x)[::-1] and x%3 and (not s or x!=10**s+1)]
                for mask in product([0,1],repeat=len(ends)):
                    z=list(can)
                    for i,stop in zip(ends,mask):
                        if stop:z[i]*=-1
                    if len(set(x for x in z if x<0))!=sum(x<0 for x in z):continue
                    yield tuple(sorted(z)),h
def solve(s,r):
    square=10**s+1 if s else 0
    const=7*(square*square+square+1)
    divisor=3**(1+bool(s))*2**r
    states=[()]
    for d in range(1,limit+1):
        B=10**d
        new=set()
        for f in states:
            for z,h in advance(f,s,r,d):
                low=const*pow(3**(1+bool(s)),-1,B)*prod((abs(p)+1)//2 for p in z)%B
                if low%10==0:continue
                prefix=int(str(low).zfill(d)[::-1])
                q=(const if s<=limit else 7)*prod(1-p for p in z if p<0)
                v=divisor*(square**2 if 0<s<=limit else 1)*prod(-p for p in z if p<0)
                # m/10^N in [q*h/(B*v), q*(9h+2)/((9B-4)*v)].
                scale=10**max(0,len(str(B*v))-len(str(q*h)))
                if q*h*scale < B*v:scale*=10
                for w in (scale,scale//10):
                    if q*h*w < 10*v*(prefix+1) and q*(9*h+2)*w*(B//10)>=(9*B-4)*v*prefix:
                        new.add(z)
        states=new
        if not states:
            assert 10**(d-1) <= 2*6**min(20,r)
            return d
    print('left',s,r,len(states),next(iter(states)),flush=True)
    return 0
for s in [0]+[2**i for i in range(limit.bit_length()+1)]:
    print('squareDegree',s,[solve(s,r) for r in range(bound+1)],flush=True)
