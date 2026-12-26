from itertools import combinations_with_replacement,product
from functools import lru_cache
from math import prod,comb
import sys
@lru_cache(30000)
def pack(n):
    return int.from_bytes(b''.join(int(x).to_bytes(2,'big') for x in str(n)),'big')
def lower(p,e):
    if p<0 and p>-10:return (-p)**e
    if e==1:return int(max(str(abs(p))))
    if p==1:return comb(e,e//2)
    if p<0 and str(-p).count('1')==2 and sum(int(c) for c in str(-p))==2:
        D=len(str(-p))-1
        return 10 if D&(D-1) else comb(e,e//2)
    if e>2:return 10
    return max(5,sum(int(c)**2 for c in str(abs(p)))+(p>0))
def choices(p,e,d):
    yield p
    if p<0:return
    top=[0,9,2,1,1][e]
    for x in range(1,top+1):
        y=p+x*10**d
        yield y
        if str(y)==str(y)[::-1] and (d%2==0 or y==11) and y%3:yield -y

@lru_cache(50000)
def advance(f,e,d):
    n=len(e)
    cap=9
    vals=list(f)
    B=65536**(d+1)
    out=set()
    def grow(i,t,cap):
        if i==n:
            if 2 in e:
                mid=e.index(2)
                if mid>=2:
                    single=1
                    for val in vals[:mid]: single=single*pack(abs(val))%B
                    if max(single.to_bytes(2*(d+1),'big'))*lower(vals[mid],2)>9:return
            h=int(''.join(map(str,t.to_bytes(2*(d+1),'little')[::2])))
            out.add((tuple(sorted(zip(e,vals))),h))
            return
        for y in choices(f[i],e[i],d):
            if i and e[i]==e[i-1] and f[i]==f[i-1] and y<vals[i-1]:continue
            if y<0 and y in vals[:i]:continue
            c=lower(y,e[i])
            if c>cap:continue
            raw=t
            for _ in range(e[i]):
                raw=raw*pack(abs(y))%B
                if max(raw.to_bytes(2*(d+1),'big'))>9:break
            else:
                vals[i]=y
                grow(i+1,raw,cap//c)
    grow(0,1,cap)
    return out
def avg(x,e,B):
    odd=[0,1,3,1,1][e]
    sig=sum(x**j for j in range(e+1))
    assert (sig*odd)%(e+1)==0
    return (sig*odd//(e+1))*pow(odd,-1,B)%B

def solve(init,limit):
    states={init}
    for d in range(1,limit+1):
        B=10**d
        new=set()
        for s in states:
            for z,h in advance(tuple(p for e,p in s),tuple(e for e,p in s),d):
                low=prod(avg(abs(p),e,B) for e,p in z)%B
                if low%10==0:continue
                L=int(str(low).zfill(d)[::-1])
                q=prod(sum(abs(p)**i for i in range(e+1)) for e,p in z if p<0)
                v=prod(e+1 for e,p in z)*prod(abs(p)**e for e,p in z if p<0)
                scale=10**max(0,len(str(B*v))-len(str(q*h)))
                if q*h*scale < B*v:scale*=10
                for w in (scale,scale//10):
                    if q*h*w<10*v*(L+1) and q*(h+1)*w*(B//10)>=(B-2)*v*L:
                        assert any(p>0 for e,p in z),z
                        new.add(z)
        if not new:return d
        if len(new)>500:raise ValueError
        states=new
    assert init in [((1,1),(4,1)),((1,1),(1,1),(4,1))]
    if len(init)==2:
        assert states=={init}
    else:
        assert states=={((1,-11),(1,j),(4,1)) for j in (1,10**limit+1)}
    return 'tail'
def groups(n):
    for a,b,c in product(range(4),range(3),range(2)):
        r=n-2*a-3*b-4*c
        if r<0 or not 1<2**a*3**b*6**c<=9:continue
        reps=[(2,1)]*a+[(3,1)]*b+[(4,1)]*c
        for h in [(),(3,),(-3,)]:
            if len(h)>r:continue
            f=tuple(sorted(reps+[(1,1)]*(r-len(h))+[(1,x) for x in h]))
            if prod(lower(p,e) for e,p in f)<=9:yield f
        if a==1 and b+c==0:yield tuple([(1,1)]*r+[(2,-3)])
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    results=[solve(z,18) for z in groups(n)]
    print(n,results,flush=True)
