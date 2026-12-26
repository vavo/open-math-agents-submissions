from verify_prior import *
from math import gcd
def factors(n):
 a=2
 while a**4<=n:
  if n%(a**4)==0:yield a
  a+=1
def value(v,t):
 return sum(c*t**k for k,c in enumerate(v))
def test(row,t,a):
 return value(row[:4],t)%a**3==value(row[4:7],t)%a**2==value(row[7:],t)%a**2==0
cnt=avail=0;norm=[]
for line in rows:
 d,m,l,r,B=json.loads(line.replace('⟨','[').replace('⟩',']'))
 for a in factors(d):
  cnt+=1
  if m%gcd(d,a**6):continue
  avail+=1
  for row,s,t in [(l,-d,m),(r,d,m+d*(len(B)+1))]:
   for i in range(a**3):
    if test(row,i,a):
     norm.append((s,t,a,i,(s*i+t)//a**6,s//a**3))
print(cnt,avail,len(norm))
print(norm[:15])
new=[v for v in norm if not any(v[-1]%d==0 and (v[-2]-m)%d==0 for d,m in pairs)]
print('new',len(new),new[:10])
print('classes',len(set((abs(v[-1]),v[-2]%abs(v[-1]))for v in new)))
