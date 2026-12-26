from collections import Counter
import sys
from math import isqrt

def prime_factors(n):
    p=3
    while p*p<=n:
        while n%p==0:
            yield p
            n//=p
        p+=2
    if n>1:yield n

def generate(B):
    for p in range(3,isqrt(B)+1,2):
        if next(prime_factors(p))!=p:continue
        e=2
        while p**e<=B:
            yield p,e,list(prime_factors((p**(2*e+1)-1)//(p-1)))
            e+=1

if __name__=='__main__':
    B=int(sys.argv[1])
    col=list(generate(B))
    bases={p for p,e,v in col}
    seeds=Counter(q for p,e,v in col for q in v)
    other={x for x in seeds if x%3==2 and seeds[x]>=2}
    print(len(col),len(bases),len(seeds),max(seeds),other)
    for q in sorted(bases|other):
        if q%3==2:
            for x in prime_factors(q*q+q+1):seeds[x]+=1
    print(sorted((q for q in seeds if q%3==1),reverse=True)[:15])
