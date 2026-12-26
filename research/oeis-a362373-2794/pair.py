from collections import Counter
from array import array
def examine(N):
 a=array('Q',[0]); sums=array('Q',[0])*(12*N);sums[0]=1
 tags=['0'];stats=Counter();tr=[]
 for n in range(1,N+1):
  last=a[-1]
  if sums[n]:y=sums[n];op='I'
  elif last>=n and not sums[last-n]:y=last-n;op='S'
  else:y=last+n;op='P'
  if y*50<n and y<5000 and not sums[y] and tags[-1]=='I':tr.append(n-1)
  a.append(y);tags.append(op);sums[y]+=n
 r={v:[] for v in tr}
 for i,v in enumerate(a):
  if v in r and i<v:r[v].append(i)
 for v,x in r.items():
  assert sum(x)==a[v]
  c=''.join(tags[i] for i in x)
  stats[c]+=1
  if a[v+1]<500:print('first',a[v+1],v+1,c,[(i,a[i-1],a[i-2]) for i in x],a[v-1])
 print(stats)
examine(2000000)
