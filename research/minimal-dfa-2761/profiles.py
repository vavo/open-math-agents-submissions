from aff import *
def unique(A,n):
 return bool(set.intersection(*[reach(A,i) for i in range(n)]))
def reach(A,i):
 p=[i];s={i}
 for j in p:
  for a in A:
   if a[j] not in s:s.add(a[j]);p.append(a[j])
 return s
def deficit(A):
 n=len(A)
 for m in range(1,n):
  for T in itertools.combinations(A,m):
   if not unique(T,n):continue
   L=orbit(T,n)
   d=n-len(ker([[x>>j&1 for j in range(n)] for x in L],n))
   if d>=m:return m
 return 0
if __name__=='__main__':
 c=collections.Counter()
 for a in samples():
  if not all(len(reach(a,i))==len(a) for i in range(len(a))):continue
  k=deficit(a)
  if not k and not c[k]:print(a,ranks(a),flush=True)
  c[k]+=1
 print(c)
