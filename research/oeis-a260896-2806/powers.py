# Critical exponents t = 3+2j with many witnesses from powers of 7.
def mul(x,y,m):
    a,b=x
    c,d=y
    return ((a*c+2*b*d)%m,(a*d+b*c)%m)

def power(x,n,m):
    if n<0:
        assert x==(1,1)
        return power((-1,1),-n,m)
    z=(1,0)
    while n:
        if n%2: z=mul(z,x,m)
        x=mul(x,x,m)
        n//=2
    return z

def data(e):
    a,b=1,0
    g=7**e
    for _ in range(e):
        a,b=3*a+2*b,a+3*b
    d=0
    while a*a+2*b*b>=17*g:
        a,b=2*b-a,a-b
        d-=1
    # alpha^2 > g lambda^2; compare via positive trace on this side.
    while a*a+2*b*b<=3*g:
        a,b=a+2*b,a+b
        d+=1
    assert 3*g<a*a+2*b*b<17*g
    return g,d

def s(j,e):
    g,d=data(e)
    m=2*g*g
    return mul(power((1,1),2*(j+d),m),power((3,1),2*e,m),m)[0]

j,period=0,6
for i in range(6):
    e=2**i
    g,d=data(e)
    r=s(j,e)%(2*g)
    if r>g: r-=2*g
    assert abs(r)<g
    for _ in range(e):
        goal=2*7*(period//6*7)
        j,=[j+u*period for u in range(7) if (s(j+u*period,e)-r)%goal==0]
        period*=7
    assert period==6*7**(2*e-1)
    assert all(min(s(j,2**l),2*7**(2*2**l)-s(j,2**l))<7**(2**l) for l in range(i+1))
    print(i+1,e,d,r,j,period)
