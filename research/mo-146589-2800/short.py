from sympy import sqrt_mod, isprime
from math import gcd
from multiprocessing import Pool
limit=1000000
spf=list(range(limit+1))
for i in range(2,1001):
    if spf[i]==i:
        for j in range(i*i,limit+1,i):
            if spf[j]==j:spf[j]=i
def run(start):
    stats=[0]*7
    for r in range(start,min(start+5000,limit+1)):
        v=r >> ((r&-r).bit_length()-1)
        mul=1
        ph=v*v
        while v>1:
            p=spf[v]
            ph=ph//p*(p-1)
            t=p
            while v%p==0:
                t*=p*p
                v//=p
            mul*=(t-1)//(p-1)
        for b in (1,2):
            m=b*r*r
            u=b*(r&-r)**2
            A=m*ph*max(u//2,1)
            S=mul*(2*u-1)
            assert S>m and S%2==1 and 1<A<m*m
            stats[0]+=1
            if gcd(A,S)!=1: continue
            stats[1]+=1
            if m>9 and (A-2)%S==0:
                print('SQUARE',r,b,m,flush=True)
            R=A-1
            rr=sqrt_mod(A*(A+8)%S,S,all_roots=True)
            if not rr: continue
            stats[2]+=1
            inv=pow(4*A,-1,S)
            for z in rr:
                assert (z*z-A*(A+8))%S==0
                for flip,h in enumerate(((3*A+z)*inv%S, (3*A+z)*((S+1)//2)%S)):
                    if h==0 or h*h>R or R%h:continue
                    stats[3]+=1
                    d,e=(R//h,h) if flip else (h,R//h)
                    if (2*A*d-3*A+e)%S:continue
                    stats[4]+=1
                    q=2*d-1
                    if q<5 or q%4!=1 or gcd(q,m)!=1:continue
                    stats[5]+=1
                    assert (A*q*(q-1)-2)%(S*(q+1))==0
                    print('CANDIDATE',m,r,b,q,m*q,isprime(q),flush=True)
                    stats[6]+=int(isprime(q))
    return stats
if __name__=='__main__':
    total=[0]*7
    with Pool(8) as pool:
        for i,row in enumerate(pool.imap(run,range(2,limit+1,5000)),1):
            total=[a+b for a,b in zip(total,row)]
            if i%10==0 or i==1:print('through',min(limit,1+5000*i),total,flush=True)
    assert total[0]==2*(limit-1)
