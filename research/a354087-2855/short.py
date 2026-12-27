from math import gcd
def sieve(x, y, p):
    # Positive positions strictly below the leading bit of x.
    H=x.bit_length()-1
    T={-(1<<i)%p for i in range(1,H) if (y>>i)&1}
    if not T: return None
    dp=[0]*H
    for j in range(1,H):
        A={0}
        for i in range(j,max(0,j-p.bit_length()),-1):
            if not ((y>>i)&1):
                A |= {(a+(1<<i))%p for a in A}
            dp[j]=max(dp[j],dp[i-1]+len(A)-1)
            if dp[j]+1+len(T)>p:return True
    return False
from collections import Counter
C=Counter()
for line in open("ascents"):
    if "composite" in line:break
    x,y,p=map(int,line.split())
    assert x<y and x&y==1 and gcd(x,y)>1 and y%p==0
    v=sieve(x,y,p)
    C[v]+=1
    if v is not True and C[v]<=4:print(x,y,p,v)
print(C)
