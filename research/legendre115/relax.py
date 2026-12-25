from expand import *
import cmath
def bs():
 out={}
 for a in it.product(range(-8,10),repeat=4):
  b=2-sum(a)
  if sum(x*x for x in a)+b*b>47: continue
  x=[z+11 for z in a+(b,)]
  c=keys5(x)
  out.setdefault(c,[]).append(x)
 return out
def keys5(v):
 return (sum(x*x for x in v),sum(x*y for x,y in zip(v,v[1:]+v[:1])))
def sig(r,d):
 return [sum((u&(((v<<d)|(v>>(5-d)))&31)).bit_count() for u,v in zip(r,r[j:]+r[:j])) for j in range(12)]
freq=[[cmath.exp(2j*cmath.pi*t*j/23) for j in range(12)] for t in range(12)]
def ok(r):
 c=[sig(r,i) for i in range(3)]
 for d in (1,2):
  a=2*cmath.cos(2*cmath.pi*d/5).real
  b=-1-a
  x=[i+a*j+b*k for i,j,k in zip(*c)]
  for f in freq:
   if x[0]+2*sum(t*u.real for t,u in zip(x[1:],f[1:]))>58.00001:return False
 return True
def valid(a,b,fd):
 for mode in (2,3):
  count=Counter()
  for r in rows(a,mode):
   count['rows']+=1
   x,y=keys(r)
   z=(1346-x,1288-y)
   if z not in M:continue
   count['5']+=1
   if not ok(r):continue
   count['spec']+=1
   print(mode,''.join(map(str,b)),','.join(map(str,r)),len(M[z]),file=fd)
  print(mode,dict(count))
if __name__=='__main__':
 M=bs()
 with open(sys.argv[1]+'.pass','w') as fd:
  for a,b in pairs(sys.argv[1]):valid(a,b,fd)
