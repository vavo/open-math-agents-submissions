from explore import *
def block(x):return rats(rats(x))
for n in range(9,111):
 for a in range(n//3+1):
  for b in range((n-3*a-1)//2+1):
   c=n-3*a-2*b-1
   x=census([a,b,c,2*a+b+1])
   y=block(x)
   if c>=a+1 and 2*b+c-a-1>=2:
    target='12'+'3'*(n-5)+'4444' if a else '1'+'3'*(n-3)+'444'
   elif c>=a+1:
    f=2*b+c-a-1
    target='12'+'3'*(n-3-f)+'4'*(2*f)+'5'*(2-f)
   elif c==a:
    target='1'+'3'*(n-3)+'444' if a and b else '1'+'3'*(n-2)+'45'
   else:
    assert y.count('1')<=a and y.count('3')>=4*c+1 and max(y)<='4'
    target=y
   assert target==y,(a,b,c,name(x),name(y),name(target))
   hit="12"+"3"*(n-6)+"4444";t=0
   while x!=hit:
    x=block(x);hit='123'+hit[2:];t+=1
    assert t<=n,(n,a,b,c,name(x),name(hit))
print('lengths 9–110')
