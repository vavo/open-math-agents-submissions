from reflect import *
import sys,time
def optimize(n,a,b,c,limit):
 g=grid(n);P=pairs(n,a,b,c)
 F=list(factors(n,g,a,b,c))
 assert P, (n,a,b,c)
 centered=(n-1)*(a+b)//2-c
 linear=[0]*len(P)
 for d,w,v,u in F:
    for k,t in u.items():linear[k]-=4*w*t*centered*(n*n//d)
 F=[(d,w,v-centered*(n*n//d),u) for d,w,v,u in F]
 gain=sum(w*(v*v-floor_energy(v,u.values())) for _,w,v,u in F)-sum(min(l,0) for l in linear)
 order=[]
 avail=set(k for *_,u in F for k in u)
 while avail:
    score={i:0 for i in avail}
    for d,w,v,u in F:
        rem=avail.intersection(u)
        for j in rem:score[j]+=w*abs(u[j])**2 * (9 if len(rem)==1 else 1)/len(rem)**3
    k=max(avail,key=score.get)
    avail.remove(k);order.append(k)
 events=[[] for _ in order]
 for l,(d,w,v,u) in enumerate(F):
    s={0}
    for j in reversed(range(len(order))):
        if order[j] not in u:continue
        t=2*u[order[j]]
        r=max(map(abs,s))+abs(v)+sum(2*abs(m) for m in u.values())
        closest=[0]*(2*r+1)
        z=sorted(s);i=0
        for k in range(-r,r+1):
            while i+1<len(z) and 2*k>=z[i+1]+z[i]:i+=1
            closest[k]=w*(k-z[i])**2
        events[j].append((l,t,closest))
        s|={m+t for m in s}
 nodes=0;V=[v for _,_,v,_ in F]
 def search(j,slack,mask):
    nonlocal nodes
    nodes+=1
    if nodes>limit:raise TimeoutError
    if j==len(order):
        y=g[:]
        for i,k in enumerate(order):
            if mask>>i&1:
                p,q=P[k];y[p],y[q]=y[q],y[p]
        assert score_grid(n,y)>score_grid(n,g)
        print('FOUND',y,flush=True);sys.exit(0)
    e=events[j]
    s0=slack+min(linear[order[j]],0);s1=slack-max(linear[order[j]],0)
    for l,t,D in e:
        h=D[V[l]]-D[V[l]-t]
        if h>0:s0-=h
        else:s1+=h
        if s0<=0 and s1<=0:return
    if s0>0:search(j+1,s0,mask)
    if s1>0:
        for l,t,D in e:V[l]-=t
        search(j+1,s1,mask|(1<<j))
        for l,t,D in e:V[l]+=t
 try:
    if gain:search(0,gain,0)
    status='exact'
 except TimeoutError:status='open'
 print(n,a,b,c,len(P),len(order),gain,nodes,status,flush=True)
score_grid=score
if __name__=='__main__':
 for n in range(13,5,-1):
    for a,b in [(1,0),(0,1),(1,1),(1,-1)]:
        if (n-1)*(a+b)%2==0:optimize(n,a,b,(n-1)*(a+b)//2,400000)
