from collections import deque
K=[(x,y) for x in range(-2,3) for y in range(-2,3) if x*x+y*y==5]
def fold(x,y):return max(abs(x),abs(y)),min(abs(x),abs(y))
def near(a):
 x,y=a
 return [fold(x+i,y+j) for i,j in K]
def face(d,l):
 for i in range(1,l+1):
  t=d-i
  for j in range(t+1):
   if (j&t)==j:
    yield 2*t,abs(2*j-t)
    yield fold(t+j,2*t-j)
def explore(d,l,extra=[],start=None):
 F=set(face(d,l))|set(extra)
 obs=F|{v for a in F for v in near(a)}
 dist={};back={}
 for u in (start or [(2*d,d)]):
  dist[u]=0;back[u]=None
 q=deque(dist)
 far=0;best=0
 while q:
  u=q.popleft()
  x,y=u
  if x+y<=2*d:
   w=[]
   while u:w.append(u);u=back[u]
   return (l,'fail',len(w),w[-1:-17:-1],w[:4])
  far=max(far,min(2*d-x,3*d-x-y))
  best=max(best,3*d-x-y)
  if dist[u]>=d:continue
  for v in near(u):
   i,j=v
   if i>2*d+6 or i+j>3*d+8 or j==0 or j==i or v in obs or v in dist:continue
   dist[v]=dist[u]+1;back[v]=u;q.append(v)
 return (l,'safe',far,best,len(dist))
if __name__=='__main__':
 for l in (1,2,3,4,5,6,7,8,12,16,32,64):print(explore(64,l))
def actual(d):
 front={(0,0)};occupied=set(); prior=set()
 births={}
 for t in range(d):
  for u in front:births[u]=t
  occupied.update(front)
  candidates={v for x in front for v in near(x)}-occupied-prior
  prior.update(candidates)
  front={v for v in candidates if sum(w in front for w in near(v))==1}
 assert front=={(2*d,d)}
 return births
def inspect(d, F, minx=0):
 obs=set(F)|{v for a in F for v in near(a)}
 src=(2*d,d)
 adj={x for x in near(src) if x not in obs and x[1] and x[0]!=x[1]}
 obs.add(src)
 out=[]
 while adj:
  a=adj.pop()
  q=deque([a])
  comp={a}
  while q:
   x=q.popleft()
   for v in near(x):
    i,j=v
    if i>2*d+4 or i+j>3*d+6 or j==0 or j==i or v in obs or v in comp:continue
    q.append(v);comp.add(v)
  adj-=comp
  out.append((sorted((i-2*d,j-d)for i,j in comp&set(near(src))),len(comp),min(i+j for i,j in comp)-2*d,max(min(2*d-i,3*d-i-j) for i,j in comp),max(i for i,j in comp)-2*d,max(i+j for i,j in comp)-3*d))
 return sorted(out)
