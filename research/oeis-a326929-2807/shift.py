from fractions import Fraction as F
states=[(0,0,0,0,0)]
# p=(a+1)B-3, q=1+bB, r=1, with a,b digits through i
for i in range(4):
    M=10**i
    new=[]
    for a,b,H,cp,cq in states:
        for x in range(1 if cp else 10):
            for y in range(1 if cq else 2):
                z=x+7*y+9*sum(map(int,str(b)))
                if z>9 or (i==0 and x==9):continue
                A=a+x*M;C=b+y*M;h=10*H+z
                for P in ([0,1] if i==0 and x==7 else [cp]):
                    for Q in ([0,M] if y and not b else [cq]):
                        if (A+1-C)%2:continue
                        L=int(str(((C-A-1)//2)%M).zfill(i)[::-1]) if i else 0
                        top=F(10*M-h,8)-F(P*M,8)-(M//Q if Q else 0)
                        if top+F(1,1000)>L and top-F(1,2)<L+1:
                            new.append((A,C,h,P,Q))
    states=new
    print(i,len(states),states[:14])
assert states==[(23,100,3279,0,100)]
