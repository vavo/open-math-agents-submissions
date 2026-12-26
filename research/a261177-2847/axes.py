from cut import *
for n in range(13,5,-1):
 axes=set()
 for i in range(n*n):
    for j in range(i):
        a=i//n-j//n;b=i%n-j%n
        d=gcd(a,b);a=2*a//d;b=2*b//d
        c=(a*(i//n+j//n)+b*(i%n+j%n))//2
        axes.add((a,b,c))
 cnt=0
 for a,b,c in sorted(axes):
    optimize(n,a,b,c,20000)
 print('single',n,cnt,'of',len(axes),flush=True)
