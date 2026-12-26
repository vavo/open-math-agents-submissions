from pathlib import Path
def replay(a,d,n,p,q):
 X={a};Y={d}
 m=1;x=a;r=s=0
 for j in range(1,n+1):
  while m in X:m+=1
  u=m
  while u in X or u-x in Y:u+=1
  if j==n:
   assert p not in Y and all(k in Y for k in range(1,p))
   assert -q not in Y and all(-k in Y for k in range(1,q))
   return (r-p,u-x-p,n-2*p,1000*n//p,s-q,1000*n//q,abs(r-s+(1 if u>x else -1))), (x,u,u-x,r,s)
  X.add(u);Y.add(u-x)
  if u>x:r+=1
  else:s+=1
  x=u
for line in Path('receiptP').read_text().splitlines():
 if line.startswith('L '):
  i,k,*args=map(int,line.split()[1:])
  stats,more=replay(*args)
  assert k==stats[i]
  print(i,args,k,more)
