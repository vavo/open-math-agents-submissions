from math import comb,gcd
from time import monotonic
from multiprocessing import Pool
from collections import defaultdict
def digits(w,a,b):
    v=[(0,0)]
    for i in range(a,b):
        v=[(x+j*w[i],z*5+j+2) for x,z in v for j in range(-2,3)]
    return v
def solve(n,target):
    w=[comb(n,i)**2 for i in range(n//2+1)]
    a=0
    g=[gcd(*w[i:]) for i in range(len(w))]
    state=[(-target,0)]
    for b in range(1,len(w)):
        if g[b]==g[b-1]:continue
        c=a
        while c<b and len(state)*5**(c-a+1)<=5**(b-c):c+=1
        group=defaultdict(list)
        if b-c>8 or len(state)>1400000:raise OverflowError((a,b,c,len(state)))
        for y,d in digits(w,c,b):group[-y%g[b]].append((y,d))
        prefix=digits(w,a,c)
        nex=[]
        for s,u in state:
            for x,z in prefix:
                for y,d in group.get((x+s)%g[b],()):
                    nex.append((s+x+y,u*5**(b-a)+z*5**(b-c)+d))
                    if len(nex)>1400000:raise OverflowError((a,b,c,len(nex)))
        state=nex
        if not state:return []
        a=b
    ans=[]
    for x,z in state:
        assert x%w[-1]==0
        if abs(x//w[-1])>1+n%2:continue
        row=[-x//w[-1]]
        for i in range(a):row.append(z%5-2);z//=5
        row.reverse()
        assert sum(x*y for x,y in zip(row,w))==target
        ans.append(row)
    return ans
def search(n):
    try:
        rows=solve(n,0)
        assert any(not any(row) for row in rows)
        hits=[]
        for row in rows:
            if row<=[0]*len(row):continue
            delta=2*sum(d*comb(n,i)*((n+2)*comb(n+2,i+1)-comb(n+2,i+2)-comb(n+2,i)) for i,d in enumerate(row))
            ext=solve(n+1,-delta)
            hits.append(([(i,d) for i,d in enumerate(row) if d],delta,len(ext),ext[:1]))
        return n,len(rows),hits
    except OverflowError as e:return n,'SKIP',str(e)
if __name__=='__main__':
    start=monotonic()
    with Pool(4) as pool:
        for n,c,h in pool.imap(search,range(1,221)):
            if h or n%10==0:print(n,c,h,round(monotonic()-start,2),flush=True)
