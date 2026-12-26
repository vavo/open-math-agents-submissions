from cones import *
def parity(V,needs):
 for E in needs:
  vals=[tuple(dot(y,x) for x in V) for y in E]
  if len(set(vals))==1:continue
  z=[max(v) for v in zip(*vals)]
  top=[i for i,v in enumerate(vals) if list(v)==z]
  if top:
   if len(top)%2==0:continue
   for j in range(len(E)):
    if j not in top:
     W={x:V[x] for x in V if dot(x,sub(E[top[0]],E[j]))==0}
     if W:yield from parity(W,needs)
   return
  for i,j in combinations(range(len(E)),2):
   W=cut(V,sub(E[i],E[j]),True)
   for k in range(len(E)):
    if not W:break
    if k!=i and k!=j:W=cut(W,sub(E[i],E[k]),False)
   if W:yield from parity(W,needs)
  return
 yield V
def solve(p):
 n=len(p)
 assert (p[1][0]-p[0][0])*(p[2][1]-p[0][1])!=(p[1][1]-p[0][1])*(p[2][0]-p[0][0])
 V={tuple(t*int(j==i) for j in range(2*n)):(0 if i<n else 1<<i) for i in range(3,2*n) for t in ([1,-1] if i<n else [1])}
 needs=[]
 for E in rows(p):
  if not V:return
  if len(E)==2:V=cut(V,sub(E[0],E[1]),True)
  else:needs.append(E)
 if V:yield from parity(V,needs)

if __name__=='__main__':
 import json
 for p in json.load(open('grids'))[:4]:
  start=monotonic()
  rays=set()
  try:
   for V in solve(p):
    rays.add(tuple(sorted(V)))
    if len(rays)>5000:raise OverflowError
  except OverflowError:print('overflow')
  print(len(p),len(rays),max(map(len,rays),default=0),round(monotonic()-start,3),flush=True)
  if rays:print(next(iter(rays))[0],flush=True)
