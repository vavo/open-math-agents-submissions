"""Generate all strictly radial-weight-improving exchanges for invert.cpp."""
from grids import *
def trades(n):
    g=grid(n)
    r=[(2*(i//n)-n+1)**2+(2*(i%n)-n+1)**2 for i in range(len(g))]
    w=[sum(sum(gcd(v,d)==1 for v in range(1,d))*(n*n//d) for d in range(2,n*n//2+1) if u%d==0) for u in g]
    return sorted([((r[i]-r[j])*(w[j]-w[i])//4,i,j) for i in range(n*n) for j in range(n*n)
                   if r[i]>r[j] and w[i]<w[j]],reverse=True)
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        for delta,i,j in trades(n):
            print(n,i,j,*grid(n))
