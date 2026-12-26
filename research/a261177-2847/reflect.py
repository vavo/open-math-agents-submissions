from grids import *
def pairs(n,a,b,c):
    u=[]
    for i in range(n*n):
        x,y=divmod(i,n)
        t=a*x+b*y-c
        if t<=0:continue
        D=a*a+b*b
        if (2*t*a)%D or (2*t*b)%D:continue
        X=x-2*t*a//D;Y=y-2*t*b//D
        if 0<=X<n and 0<=Y<n:u.append((i,n*X+Y))
    return u
def factors(n,g,a,b,c):
    P=pairs(n,a,b,c)
    y=[a*(i//n)+b*(i%n)-c for i in range(n*n)]
    for d in range(2,n*n//2+1):
        V=sum(y[i] for i,j in enumerate(g) if j%d==0)
        u={t:y[i]*((g[i]%d==0)-(g[j]%d==0)) for t,(i,j) in enumerate(P) if (g[i]%d==0)!=(g[j]%d==0)}
        if u:yield d,sum(gcd(d,j)==1 for j in range(1,d)),V,u
def floor_energy(v,u):
    s={v}
    for t in u:s|={w-2*t for w in s}
    return min(i*i for i in s)
if __name__=='__main__':
    for n in [12,13]:
        g=grid(n)
        for a,b,c in [(1,0,(n-1)//2),(1,1,n-1),(1,-1,0)]:
            F=list(factors(n,g,a,b,c))
            print(n,a,b,c,len(pairs(n,a,b,c)),len(F),sum(w*v*v for d,w,v,u in F),sum(w*floor_energy(v,u.values()) for d,w,v,u in F))
            print([(d,len(u),w*(v*v-floor_energy(v,u.values()))) for d,w,v,u in F if v*v>floor_energy(v,u.values())][:22])
