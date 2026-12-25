from math import comb
from shell import solve
from collections import defaultdict
p={(0,0):1}
seen={}
for t in range(223):
 for (i,j),s in p.items():
    if i+j==t: assert s==comb(t,i)
    if i+j+2==t:
        assert s==t*comb(t,i+1)-comb(t,i+2)-comb(t,i)
        seen[i,j]=s
 q=defaultdict(int)
 for (i,j),s in p.items():
    for a,b in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
        if a>=0 and b>=0:q[a,b]+=s
 p=q
def test(n,target):
 w=[comb(n,i)**2 for i in range(n//2+1)]
 bound=[]
 b=0
 for i,x in enumerate(w):
    bound.append(b)
    b+=x*(1 if 2*i==n else 2)
 def check(k,v):
    if k<0:return v==0
    m=1 if 2*k==n else 2
    return any(abs(v-u*w[k])<=bound[k] and check(k-1,v-u*w[k]) for u in range(-m,m+1))
 return check(len(w)-1,target)
for n in range(1,220):
 for row in solve(n,0):
    if row>[0]*len(row):
        target=-sum(2*d*comb(n,i)*seen[i,n-i] for i,d in enumerate(row))
        assert not test(n+1,target)
        print(n,target)
print('cross-check passed')
