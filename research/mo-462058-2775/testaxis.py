from axis import weights
from itertools import combinations,product
w=weights(52)
choices=[(a,b) for a,b in product((-1,0,1),repeat=2) if not a*b]
def h(i):return (i+1)*(i+4)
def k(i):return (i+2)*(i+3)
def l(i):return 3*(i+4)**2*(i+3)**2-2*(i+4)**2*(i+3)*(i+2)
def m(i):return l(i)-12*(i+4)**2+6*(i+4)*(i+3)
def two(i,r):return h(i)+h(r)+k(r-i)-2*(r+1)*(i==1)
def four(i,r):
    return m(i)+l(r-i)+3*h(i)*k(r-i)+3*h(r)*(h(i)+k(r-i))-6*(r+2)*(r+1)*(i==2)
for r in range(3,51):
    for i in range(1,r):
        assert two(i,r)==2*w[i,r][1]
        if i>1:assert four(i,r)+m(r)==12*w[i,r][2],(i,r)
    for p,q in combinations(range(1,r),2):
        for a,b in choices:
            if w[p,r][1]-w[q,r][1]+a:continue
            s=w[p,r][2]-w[q,r][2]+a*w[r,r+1][1]+b*(w[p,r+1][1]-w[q,r+1][1])
            assert all(s+c*(1+b)+d*a for c,d in choices),(p,q,r,a,b)
print('All r=3..50 excluded. Both normalized formulas matched the reflected path counts.')
