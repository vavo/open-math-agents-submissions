"""Arithmetic checks for primary input restrictions. Not a circuit enumeration."""
def B(n,r):return 3*n-5-int((n+r)%3==0)
def rank(v):
 basis={}
 for x in v:
  while x:
   i=x.bit_length()
   if i not in basis:
    basis[i]=x
    break
   x^=basis[i]
 return len(basis)
for n in range(5,101):
 for r in range(3):
  a=(n+r)%3
  assert min(B(n,r)-B(n-1,r-b) for b in range(2))==3-int(a==0)
  assert B(n,r)-B(n-1,(r+1)%3)==3
  if a==1:assert [B(n,r)-B(n-1,r-b) for b in [0,1]]==[4,3]
  if n<=15:
   s=[x for x in range(1<<(n-1)) if (x.bit_count()-r)%3!=1]
   assert rank(x^s[0] for x in s)==n-1
  if a==1:
   assert B(n,r)-B(n-2,r)==6
   if n>=6:
    assert any(((t-r)%3==0)!=((t+4-r)%3==0) for t in range(n-3))
print("OK: layers through n=15 and gate inequalities through n=100")
