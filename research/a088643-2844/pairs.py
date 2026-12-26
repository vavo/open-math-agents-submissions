from math import isqrt
limit=3000
p=set(x for x in range(2,2*limit+2) if all(x%j for j in range(2,isqrt(x)+1)))
def study(n):
 m={};lev={};k=n
 while k>=2:
  q=next(x for x in range(2*k-1,k,-2) if x in p)
  for i in range(q-k,k+1):m[i]=q-i;lev[i]=k
  k=q-k-1
 r=[n];unused=set(range(1,n))
 while unused:
  x=next((x for x in sorted(unused,reverse=True) if x+r[-1] in p),None)
  if not x:break
  r.append(x);unused.remove(x)
 return r,m,lev
if __name__=='__main__':
 seen=set()
 for n in range(2,600):
  r,m,l=study(n)
  pos={x:i for i,x in enumerate(r)}
  intervals=[(pos[x],pos[m[x]],x,m[x]) for x in r if x in m and pos[m[x]]>pos[x]+1]
  for a,b,x,y in intervals:
   for label,fail in [('lowerInside',any(j<=l[x] for j in r[a+1:b])),('lowerLayer',any(l.get(j,0)<l[x] for j in r[a+1:b])),('twinSplit',any(i!=a and l[u]==l[x] and i<b and j>a for i,j,u,v in intervals)),('cross',any(a<i<b<j for i,j,u,v in intervals)),('incompleteTop',min(l[x],min(r[a+1:b]))<l[x]),('partialJoin',a+2<b and r[a+2]!=m.get(r[a+1]))]:
    if fail and label not in seen:seen.add(label);print(label,n,x,y,r[:min(b+2,40)],intervals[:6])
