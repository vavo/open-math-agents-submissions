from math import gcd,isqrt
def certify(m,string,branch):
 assert all(m%i for i in range(2,isqrt(m)+1))
 def leg(i):
  x=pow(i,(m-1)//2,m)
  assert x in (0,1,m-1)
  return -1 if x>1 else x
 powers={1}
 for base in [2,3,m-1]:
  s=1;old=set(powers)
  while True:
   s=s*base%m
   if s in old:break
   powers.update(i*s%m for i in old)
 a=[0]*m
 r=0
 for j in range(1,m):
  if a[j]:continue
  for y in powers:
   i=j*y%m
   assert not a[i]
   a[i]=leg(i)*(1 if string[r]=='+' else -1)
  r+=1
 assert r==len(string)
 k=branch*m
 f=[a[i%m]*(1 if branch==1 else (0,1,-1)[i%3]) for i in range(k)]
 assert f[1]==1
 s=0; mx=0; hit=None; real=0
 for i in range(1,k):
  assert (not f[i])==(gcd(i,k)>1)
  assert f[i]==f[-i] and f[2*i%k]==-f[i]
  assert f[3*i%k]==(0 if branch==3 else f[i])
  if i<=k//2:
   s+=f[i];mx=max(mx,s)
   assert s>=0
   real+=leg(i)*(1 if branch==1 else (0,1,-1)[i%3])
   if real<0 and not hit:hit=i
 assert s==0 and hit
 print('k',k,'m',m,'orbits',r,'order',len(powers),'min',0,'max',mx,'actual first negative',hit)
 for j in range(2,k):
  for i in range(1,k):
   if f[i*j%k]!=f[i]*f[j]:
    print('fails at',i,j,'values',f[i],f[j],f[i*j%k])
    return
 raise AssertionError
if __name__=='__main__':certify(119191,open('cuts.log').read().split()[-1],3)
if __name__=='__main__':certify(145501,open('primecuts.log').read().split()[-1],1)
