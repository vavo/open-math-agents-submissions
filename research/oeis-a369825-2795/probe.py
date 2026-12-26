from math import gcd,prod
ps=[2]
r=2
a=[1,2];used=set(a);ptr={};s=[1,2];step=0
for i in range(3,70001):
 w=r//s[-2];m=ptr.get(w,1)
 while w*m in used:m+=1
 ptr[w]=m+1
 x=w*m;assert x not in used
 a.append(x);used.add(x)
 v=w;t=m
 for p in ps:
  if p>t:break
  if t%p==0:
   if v%p:v*=p
   while t%p==0:t//=p
 if t>1:
  assert t==m
  if True:print(i,t, i-step, w.bit_length(), r.bit_length(),min(r//y for y in s[step-1:-2]+[1]),min(y for y in s[step+1:]+[r]), flush=True)
  step=i;r*=t;ps.append(t);v*=t
 s.append(v)
ref=[tuple(map(int,l.split())) for l in open('terms') if l.strip() and l[0].isdigit()]
assert all(a[i-1]==v for i,v in ref)
print('checked',len(ref))
