from math import gcd,lcm
from collections import Counter
def segments(B,C):
 L=lcm(*range(1,C+1))
 for n in range(1,L+1):
  d=gcd(n,L)
  if not 2<=d<=B:continue
  m=n
  path=[d]
  while True:
   m+=d
   h=next((j for j in range(d+1,C+1) if m%j==0),None)
   if h is None:
    if gcd(m,L)==d:yield n,m,path
    break
   m+=h
   d=next(j for j in range(h-1,0,-1) if m%j==0)
   if not 2<=d<=B:break
   path+=[h,d]
if __name__=='__main__':
 for b in [3,4,5,6,7,8]:
  s=list(segments(b,12))
  print(b,len(s),Counter((p[0],p[-1]) for n,m,p in s).most_common(12))
  for n,m,p in s:
   if gcd(n-m,27720)==1:print('same',n,m,p);break
