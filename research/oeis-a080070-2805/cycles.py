from functools import cache
@cache
def gen(n):
 if n==0:return [()]
 return [(a,)+b for i in range(n) for a in gen(i) for b in gen(n-1-i)]
@cache
def D(t):return D(t[0])+(D(t[1:]),) if t else ()
def cycles(n):
 seen=set()
 for t in gen(n):
  if t in seen:continue
  w=[];u=t
  while u not in seen:
   w.append(u)
   seen.add(u);u=D(u)
  yield w
def rg(t):
 if len(t)==1 and t[0]:return False
 if any(not u for u in t[1:-1]):return False
 return all(rg(u) for u in t)
if __name__=='__main__':
 for n in range(2,13):
  vals=[]
  for w in cycles(n):
   if not any(rg(t) for t in w):continue
   r=[len(t) for t in w];l=len(r)
   vals.append((sum(r)/l,l,r.count(1)/l,sum(i>2 for i in r)/l,max(r)))
  print(n,len(vals),min(vals),max(vals),min(x[2] for x in vals),min(x[3] for x in vals))
