exec(open('relays.py').read().split('total=0')[0])
ports=[[j for j in range(4,88) if t[j][1]==i] for i in range(4)]
ex=[-1 if i<4 or t[i][1]<4 else x for i,x in enumerate(c)]
for l in range(3):
 for h in range(3,6):
  cc={v:min(z) for z in comps(ex,l,h) for v in z}
  labs=[[cc[next(v for v in adj[j] if ex[v]==l)] for j in g] for g in ports]
  print(l,h,labs)
  from itertools import product
  good=[]
  for p in product(range(3),repeat=4):
   a,b,d,e=(labs[i][p[i]] for i in range(4))
   if a==d or b==e:continue
   u=c[:]
   for i,g in enumerate(ports):
    s=g[p[i]];r=next(j for j in g if u[j]==h)
    u[s],u[r]=u[r],u[s]
   chosen=None
   for x,y in ((1,3),(0,2)):
    if {labs[i][p[i]] for i in (x-1,x)} & {labs[i][p[i]] for i in (y-1,y)}:continue
    v=u[:]
    v[v.index(l)],v[x]=v[x],l
    v[v.index(6)],v[y]=v[y],6
    assert v[x]==l and v[y]==6
    z=next(z for z in comps(v,l,h) if x in z)
    w=[l+h-a if i in z else a for i,a in enumerate(v)]
    w[y]=l
    assert all(w[j]!=w[i] for i in range(88) for j in adj[i])
    chosen=(p,x,y,sorted(z))
    break
   assert chosen
   good.append(chosen)
  assert good
  print('works',len(good),good[0])
