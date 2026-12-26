from explore import *
n1=n2=0
for a in range(1,30):
 for b in range(30):
  for c in range(65):
   d=2*a+b+1
   x=census([a,b,c,d]);y=rats(x);z=rats(y)
   assert min(y)>='5'
   if max(z)>'4':continue
   if c>=a+1:
    assert z=='12'+'3'*(len(z)-6)+'4444'
    n1+=1
   else:
    assert z.count('3')>=max(1,3*c)
    n2+=1
print(n1,n2)
