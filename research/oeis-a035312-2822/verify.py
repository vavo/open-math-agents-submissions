from itertools import accumulate,count
prev=[]
used=set()
idx=0
tab=[tuple(map(int,x.split())) for x in open('sequence')]
for n in range(151):
 offsets=list(accumulate(prev,initial=0))
 first=next(x for x in count(1) if all(x+d not in used for d in offsets))
 prev=[first+d for d in offsets]
 assert len(set(prev))==n+1
 for v in prev:
  assert (idx,v)==tab[idx]
  idx+=1
 used.update(prev)
assert idx==len(tab)
print(idx,len(used),prev[0])
