from math import gcd
def W(j,r):
 a,b=1,0
 for i in bin(j)[2:]:
  a,b=(a*a+b*b)%r,(2*a*b+b*b)%r
  if i=='1':a,b=b,(a+b)%r
 return a,b
def full(r,k):
 a=k
 for i in range(2,k+1):
  if a%i:continue
  if W(k//i,r)==(1,0):return False
  while a%i==0:a//=i
  if a==1:break
 return W(k,r)==(1,0)
def prime(r):return all(r%i for i in range(2,int(r**.5)+1))
ps=[];qs=[]
for r in range(47,20000,2):
 if not prime(r) or pow(129,(r-1)//2,r)!=1:continue
 if r%3==1 and r%5 in (2,3) and r<3000 and full(r,2*r+2):ps.append(r)
 if r%12==11 and r%5 in (1,4) and full(r,r-1):qs.append(r)
for p in ps:
 good=[j for j in range(2*(p+1)) if W(j,p)[1]==p-5 and j%2==0]
 print(p,good,flush=True)
 for q in qs:
  if q<=p or gcd(p*(p+1),(q-1)//2)!=1:continue
  for sign in [1,-1]:
   x=q*q%(p+1)
   fs=[]
   for i in range(1,p+2):
    if (2*sign*x-4)%(2*p+2) in good:fs.append(2*i)
    if x==1:break
    x=x*q*q%(p+1)
   if not fs:continue
   for e in range(2 if sign==1 else 3,360,2):
    if W((2*pow(p,e,q-1)-4)%(q-1),q)[1]!=q-5:continue
    print('prime-level',p,q,e,fs,flush=True)
    P=p**(e-1); A=P*(p+1)
    for f0 in fs:
     t=pow((q-1)//2,-1,A)
     c=(A//2+4)*t%A
     d=2*p*P*q*t%A
     y=pow(q,1-f0,A)*c%A
     z=pow(q,-2*i,A)
     for k in range(50000):
      h=(y-d)%A
      y=y*z%A
      if h%3 or h*(q-1)>2*P*(q-p-1):continue
      f=f0+k*2*i
      J=2*pow(p,e)*pow(q,f)-4; Q=(q-1)*q**(f-1); L=A*Q
      j=J-L+h*Q
      assert 0<j<=L<J and j%3==0 and (J-L)%3==0 and (j+J)%(2*A)==A and W(J%(2*p+2),p)[1]==p-5 and W(J%(q-1),q)[1]==q-5
      print('compatible',p,q,e,f,h, 'mod squares', (W(J%(2*p*(p+1)),p*p)[1]+5)%(p*p),(W(J%(q*(q-1)),q*q)[1]+5)%(q*q))
      quit()
