from itertools import combinations
def mul(a,b):
 c=0
 while b:
  if b&1:c^=a
  b>>=1;a<<=1
  if a>=q:a^=p
 return c
def power(a,r):
 b=1
 while r:
  if r&1:b=mul(b,a)
  a=mul(a,a);r>>=1
 return b
def gcd(a,b):
 while b:
  if a.bit_length()<b.bit_length():a,b=b,a
  if not b:break
  a^=b<<(a.bit_length()-b.bit_length())
 return a
def test(b):
 global p,q
 n=len(b)
 if not n%2:return
 f=next(f for f in range(1,32) if (2**f-1)%n==0)
 q=2**f
 for p in range(q+1,2*q,2):
  u=power(2,(q-1)//n)
  if power(u,n)==1 and all(power(u,j)!=1 for j in range(1,n)) and all(gcd(p,power(2,2**j)^2)==1 for j in range(1,f//2+1)) and power(2,q)==2:break
 s=[i for i,x in enumerate(b) if x=='1']
 t=[power(u,i) for i in s]
 M=[[0]*len(s) for _ in range(n)]
 for i,j in combinations(range(len(s)),2):
  a=M[(s[i]+s[j])%n]
  c=power(t[i]^t[j],q-2)
  assert mul(c,t[i]^t[j])==1
  a[i]^=c;a[j]^=c
 V={}
 for a in M:
  for j,r in V.items():
   if a[j]:a=[x^mul(a[j],y) for x,y in zip(a,r)]
  for j,x in enumerate(a):
   if x:
    assert mul(x,power(x,q-2))==1
    V[j]=[mul(z,power(x,q-2)) for z in a];break
 print(n,len(s),f,p,u,len(s)-len(V),flush=True)
for l in open('bases'):test(l.strip())
for n,k in [(15,3),(27,3),(35,7),(39,3),(51,3),(55,11)]:test(''.join('1' if i%(n//k) else '0' for i in range(n)))
