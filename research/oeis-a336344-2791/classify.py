from math import gcd,prod
import json
M=186624000
B=[8,27,125,343]
R=[109,173,234,359,373,484,734,773,973]
E=json.load(open('entries.json'))
U=prod(B)
count=0
for r in R:
 base=121794+186624*r
 hit=[set() for b in B]
 for n,k,p,u,h in E:
  w=2*u*p**2*h*(h//gcd(2*u*p,h))**2
  assert 3*w<=n<4*w and abs(p*k-u*n)==h
  g=gcd(M,w)
  if (n-base)%g:continue
  q=w//g;i=((n-base)//g*pow(M//g,-1,q))%q
  for z,b in enumerate(B):
   if b%q==0:hit[z].update(range(i,b,q))
 left=[b-len(s) for b,s in zip(B,hit)]
 count+=prod(left)
 print(r,left,prod(left))
allcases=U*len(R)
print(count,allcases,100-100*count/allcases)
