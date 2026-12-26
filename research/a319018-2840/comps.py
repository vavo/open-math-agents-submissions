from wall import *
def get(b,t):
 front={u for u in b if b[u]==t}
 H={u for u in b if b[u]<t}
 H|={v for u in H for v in near(u)}
 return front,H
def explore2(b,t,R):
 F,H=get(b,t)
 remain=F.copy()
 while remain:
  v=remain.pop()
  q=deque([(v,0)])
  seen={v}
  while q:
   a,i=q.popleft()
   if i>=R:continue
   for p in near(a):
    if p in H or p in seen or p[1]==0 or p[0]==p[1]:continue
    seen.add(p)
    q.append((p,i+1))
  print(sorted(seen&F),len(seen),[(min(f(x,y) for x,y in seen),max(f(x,y)for x,y in seen))for f in (lambda x,y:x,lambda x,y:y,lambda x,y:x+y,lambda x,y:x-y)])
  remain-=seen
if __name__=='__main__':
 b=actual(256)
 for d in (32,64,128):explore2(b,d*3//2,d)
