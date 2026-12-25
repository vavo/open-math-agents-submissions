from testnorm import determinant
from binary import *
from relax import sig
def realnorm(b):
 def eff(i,j):return b[abs(i-j)] + (b[min(i+j,23-i-j)] if j else 0)
 return determinant([[eff(i,j)-eff(11,j) for j in range(11)] for i in range(11)])
def candidates():
 lookup=defaultdict(list)
 for l in open('orbit1'):
  if not l.startswith('row 2 '):continue
  _,mode,q,x,m=l.split()
  r=construct(x,int(mode),int(m))
  p,t,u=[sig(r,d) for d in range(3)]
  assert t==u
  lmb=[58*int(i==0)-c+d for i,(c,d) in enumerate(zip(p,t))]
  n=realnorm(lmb)
  lookup[x].append((n,m,r))
 return lookup
if __name__=='__main__':
 lookup=candidates()
 ns=Counter()
 for l in open('found'):
  _,x,y=l.split()
  for n,m,r in lookup[x]:ns[n]+=1
 print(len(ns),sum(ns.values()),min(ns),max(ns),ns.most_common(3))
 open('norms','w').write('\n'.join(map(str,ns))+'\n')
