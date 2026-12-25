from math import gcd
def start(r,t,depth):
 if t==2*r+1:return [(r,t,True)]
 a=gcd(t+1,r+1)
 states=[(r+1,t+1-h)for h in range(1,a+1,2) if a%h==0 and gcd(t+1-h,r+1)==h and 2*(r+1)+1<=t+1-h]
 return states
for r,t in [(8,25),(16,49),(133,399)]:
 path=[(r,t)]
 for d in range(300):
  if not path:break
  assert all(len(i)==2 for i in path)
  print(d,len(path),path[:4])
  path=set(j for i in path for j in start(*i,d))
  path=list(path)
