import json,sys,math,functools
from screen import intervals
rows,cert=json.load(open(sys.argv[2]))
@functools.cache
def check(n):
 assert n>=2
 if n<=200000:
  assert all(n%d for d in range(2,math.isqrt(n)+1))
  return
 f=1;seen=set()
 for p,e,w in cert[str(n)]:
  assert p not in seen and p<n and e>0
  seen.add(p)
  check(p)
  f*=p**e
  assert (n-1)%f==0
  assert pow(w,n-1,n)==1 and math.gcd(pow(w,(n-1)//p,n)-1,n)==1
 assert f*f>n
assert [(x,y) for x,y,z in rows]==[(x,y) for x,y,*_ in intervals(sys.argv[1])]
for x,y,z in rows:
 assert x<=z<=y
 check(2*z*z-1)
 if x==8158**3:
  print('narrow interval',x,y,z,2*z*z-1,cert[str(2*z*z-1)])
print(len(rows),'passed')
