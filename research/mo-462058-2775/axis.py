from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def raw(t,i,j):
    return 0 if (i+j+t)%2 else C(t,(t+i+j)//2)*C(t,(t+i-j)//2)
def G(t,p,x,y):
    return raw(t,x-p,y)-raw(t,x+p+2,y)-raw(t,x-p,y+2)+raw(t,x+p+2,y+2)
def conv(a,b,n):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(n)]
def weights(N):
    a=[[G(p+2*t,0,p,0) for t in range(N+1-p)] for p in range(N+1)]
    return {(i,j):conv(conv(a[i],a[j],N+1-j),[G(j-i+2*t,i,j,0)-G(j-i+2*t,i,0,j) for t in range(N+1-j)],N+1-j) for j in range(2,N+1) for i in range(1,j)}
if __name__=='__main__':
    N=23
    w=weights(N)
    def go(start,stop,a,b,tail):
        n=len(tail)
        j=N+1-n
        if j>stop or not tail:return (j,a,b)
        opts=[]
        for s,t in ((0,0),(1,0),(-1,0),(0,1),(0,-1)):
            m=[(i,c*s) for i,c in b if s]+[(i,c*t) for i,c in a if t]
            if tail[0]+sum(c for i,c in m):continue
            z=[tail[k]+sum(c*w[i,j][k] for i,c in m) for k in range(1,n)]
            opts.append(go(start,stop,a+([(j,s)] if s else []),b+([(j,t)] if t else []),z))
        return max(opts,default=(j,a,b))
    for r in range(5,N):
        z=max(go(r,N,[(p,1),(r-p,-1)],[(r,1)],[w[p,r][k]-w[r-p,r][k] for k in range(1,N+1-r)]) for p in range(2,(r+1)//2))
        print(r,z,flush=True)
