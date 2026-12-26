from itertools import accumulate,count
from collections import Counter
import sys
def build(N):
 used={};prev=[];m=1
 for n in range(N):
  while m in used:m+=1
  offsets=list(accumulate(prev,initial=0))
  bad={}
  for x in count(m):
   if x in used:continue
   hits=[(k,*used[x+y]) for k,y in enumerate(offsets[1:],1) if x+y in used]
   if not hits:break
   bad[x]=hits
  prev=[x+y for y in offsets]
  yield n,m,x,bad
  for k,v in enumerate(prev):used[v]=(n,k)
if __name__=='__main__':
 N=int(sys.argv[1])
 seq=list(build(N))
 pairs=[(n,m,x,k,i,j) for n,m,x,b in seq for k,i,j in b.get(m,[])]
 first=[(n,m,x,*b[m][0]) for n,m,x,b in seq if m in b]
 print('blocked',len(first),'hits',len(pairs))
 print('first',Counter((k,j) for n,m,x,k,i,j in first).most_common(16))
 print('high',sorted(pairs,key=lambda t:-t[3])[:6])
 print('offset',Counter(j-k for n,m,x,k,i,j in pairs))
 print('all offset',Counter(j-k for n,m,x,b in seq for row in b.values() for k,i,j in row))
 print('m lag',max((2*n-m,n,m) for n,m,x,b in seq))
 print('x lag',max((x-2*n,n,x) for n,m,x,b in seq))
 print('longest',Counter(m for n,m,x,b in seq).most_common(5))
