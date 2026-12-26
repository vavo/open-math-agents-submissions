from chains import *
n=256
def prod(*t):
 a,*l=t
 for b in l:a=[mult(x,b) for x in a]
 return a
def add(*t):
 a,*l=t
 for b in l:a=[x^y for x,y in zip(a,b)]
 return a
def div(h,b):
 t=[]
 for i in range(n):t.append(b[i]^mult(h[i]^(1<<i),t))
 return t
X=[(1<<i)>>1 for i in range(n)]
I=[1<<i for i in range(n)]
A,B,C=([row(i,k) for i in range(n)] for k in range(3))
H=[row(i+1,0)>>1 for i in range(n)]
T=div(A,B)
R=div(H,B)
S=div(H,C)
W=div(H,prod(X,H))
def pp(a):print([hex(x) for x in a[:10]], len(piv(a)))
