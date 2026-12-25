from collections import Counter,defaultdict
def observe(red,n):
    p={(0,0):Counter({0:1})};obs=[]
    for s in range(n+1):
        if s%2==0:obs.append(p.get((0,0),Counter()))
        q=defaultdict(Counter)
        for (x,y),a in p.items():
            for v in ((x+1,y),(x,y+1),(x-1,y),(x,y-1)):
                if min(v)>=0 and sum(v)+s+1<=n:
                    for i,c in a.items():q[v][i+(v in red)]+=c
        p=q
    return obs
if __name__=='__main__':
 A={(1,0),(5,0),(0,2),(0,3)}
 for i,(p,q) in enumerate(zip(observe(A|{(6,0)},18),observe(A|{(0,6)},18))):
    p.subtract(q)
    print(2*i,sorted((x,c)for x,c in p.items() if c),[sum(x**k*c for x,c in p.items())for k in (1,2,3)])
