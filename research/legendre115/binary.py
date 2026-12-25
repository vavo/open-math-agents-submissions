from expand import *
from collections import defaultdict
def construct(half,mode,m):
 a=list(map(int,half));a+=a[:0:-1]
 masks=[[0],[1],[12,18],[13,19],[30],[31]]
 r=[]
 for i in a[:12]:
  opts=masks[i]
  r.append(opts[m%len(opts)])
  m//=len(opts)
 r=r+[({18:12,12:18,19:13,13:19}.get(x,x) if mode==2 else x) for x in r[:0:-1]]
 return r
def loadrows(path):
 lookup=defaultdict(list)
 for l in open(path):
  if not l.startswith('row '):continue
  _,mode,q,x,m=l.split()
  r=construct(x,int(mode),int(m))
  u,v=keys(r)
  lookup[x].append(((1346-u,1288-v),r))
 return lookup
def good(x,y):
 b=list(map(int,y))
 a=list(map(int,x));a+=a[:0:-1]
 assert sum(b)==57
 assert all(i+j==280+58*(k==0) for k,(i,j) in enumerate(zip(paf(a),paf(b))))
 n=sum(i%2 for i in b)
 f=sum(i//2==2 for i in b)
 g=sum(i in [2,3] for i in b)
 return {keys5([n,f+i,f+g-i,f+g-i,f+i]) for i in range(g+1)}
def keys5(v):
 return (sum(x*x for x in v),sum(x*y for x,y in zip(v,v[1:]+v[:1])))
if __name__=='__main__':
 lookup=loadrows('orbit1');counts=Counter()
 with open(sys.argv[1]+'.todo','w') as fd:
  for l in open(sys.argv[1]):
   if not l.startswith('found '):continue
   _,x,y=l.split()
   possibilities=good(x,y)
   counts['pairs']+=1
   for target,r in lookup[x]:
    counts['candidates']+=1
    if target in possibilities:
     counts['go']+=1
     print(y,*r,file=fd)
 print(counts)
