from math import gcd
def jacobi(a,n):
 s=1
 while a:
  while not a%2:
   a//=2
   if n%8 in (3,5):s=-s
  if a%4==n%4==3:s=-s
  a,n=n%a,a
 return s if n==1 else 0
def evaluate(m):
 b=(m-1)//6
 P=[0]; S=[0]
 for i in range(1,m):
  P.append(P[-1]+jacobi(i,m))
  S.append(S[-1]+jacobi(i,3*m))
 for i in range(m,9*b+2):S.append(S[-1]+jacobi(i,3*m))
 h=P[b]
 assert h==P[3*b] and P[2*b]==2*h
 for t in range(b+1):
  a,r,c=P[t],P[2*b-t],P[2*b+t]
  assert [S[3*t],S[6*b-3*t],S[6*b+3*t+1]]==[c-r,c-a,r-a]
  assert a+r+c==4*h-P[3*t]
 for t in range(b+1):
  a,r,c=P[t],P[2*b-t],P[2*b+t]
  if t<b: assert S[3*t+1]==c-P[2*b-t-1]
  if t: assert S[6*b+3*t]==r-P[t-1] and S[6*b-3*t+1]==c-P[t-1]
 ok=all(P[t]<=P[2*b-t]<=P[2*b+t] for t in range(b+1))
 ok=ok and all(P[t]<=P[2*b-t-1]<=P[2*b+t] for t in range(b))
 assert ok==(min(S)>=0)
 return min(S)>=0,all(P[t]<=P[2*b-t]<=P[2*b+t] for t in range(b+1)),min(P),max(P)-2*h,h,S.index(-1) if -1 in S else None
for m in range(7,6000,24):
 a,r,u,v,h,j=evaluate(m)
 if a or r:print(m,a,r,u,v,h,j)
