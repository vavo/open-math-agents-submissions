from fractions import Fraction as F
import sys,math,json
def equations(b,p,q,c,r,d):
 # 16 X
 h=24*p;i=24*q+8;j=24*r+24*b+6*p*p
 k=48*p*q+24*c+24*b*b-12*p*(3*q+1)
 v=8*(p**3+3*q*q+6*p*r+3*d+6*b*c+b**3)-3*p*(12*r+12*b+3*p*p)-(3*q+1)**2*2
 return (256*(6*q*r+3*p*p*q+6*b*d+3*c*c+3*b*b*c)-2*h*k-2*i*j,
         256*(3*r*r+3*p*p*r+3*p*q*q+6*c*d+3*b*b*d+3*b*c*c)-2*h*v-2*i*k-j*j,
         256*(6*p*q*r+q**3+3*d*d+6*b*c*d+c**3)-2*i*v-2*j*k,
         256*(3*p*r*r+3*q*q*r+3*b*d*d+3*c*c*d)-2*j*v-k*k)
def approx(x,m):
 a,b=m,x%m;u,v=0,1
 while 2*b*b>=m:
  t=a//b;a,b=b,a-t*b;u,v=v,u-t*v
 if v and 2*v*v<m and math.gcd(v,b)==1:return F(b,v)
def matrix(x,P):
 cols=[];base=equations(*x)
 for j in range(2,6):
  x[j]+=P
  cols.append([(i-w)//P%P for i,w in zip(equations(*x),base)])
  x[j]-=P
 a=[[i%P for i in row]+[int(j==k) for k in range(4)] for j,row in enumerate(zip(*cols))]
 for i in range(4):
  j=next((l for l in range(i,4) if a[l][i]),None)
  if j is None:return
  a[i],a[j]=a[j],a[i]
  c=pow(a[i][i],-1,P);a[i]=[u*c%P for u in a[i]]
  for j in range(4):
   if i!=j:
    a[j]=[(u-a[j][i]*v)%P for u,v in zip(a[j],a[i])]
 return [r[4:] for r in a]
def run(P,R,B):
 pars=[[] for _ in range(P)]
 for d in range(1,R+1):
  for n in range(-R,R+1):
   if math.gcd(d,n)==1:pars[n*pow(d,-1,P)%P].append(F(n,d))
 ct=bad=seen=0
 for line in open('roots'+str(P)):
  if not line.startswith('hit'):continue
  x=list(map(int,line.split()[3:]))
  if B==0 and x[0]:continue
  assert not any(i%P for i in equations(*x))
  ct+=1;A=matrix(x,P)
  if not A:bad+=1;continue
  for b in pars[x[0]]:
   if max(abs(b.numerator),b.denominator)>max(1,B) or (not B and b):continue
   for p in pars[x[1]]:
    seen+=1;m=P;M=P**11
    y=[v.numerator*pow(v.denominator,-1,M)%M for v in (b,p)]+x[2:]
    for j in range(10):
     f=[-(e//m)%P for e in equations(*y)]
     for i,r in enumerate(A):y[i+2]+=sum(t*u for t,u in zip(r,f))%P*m
     m*=P
    v=[b,p]+[approx(u,M) for u in y[2:]]
    if None not in v and not any(equations(*v)):print('found',*v,flush=True)
 print('fixed',ct,'singular',bad,'lifted',seen)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
