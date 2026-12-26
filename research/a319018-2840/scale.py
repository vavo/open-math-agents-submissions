from tiles import *
def probe(d,r):
 def part(h,z):return {(-x,y-z)for x,y in h if abs(y-z)<=r}
 b,h=advance({(0,0)},set(),r,d)
 print(d,r,'single',len(b),sorted(b)[:8],flush=True)
 states=[set(),part(h,-d),part(h,d)]
 for a,c in product(range(3),repeat=2):
  S={(0,i) for i,j in [(0,a),(2*d,c)] if j}
  M=states[a]|{(x,y+2*d) for x,y in states[c]}
  b,h=advance(S,M,r,d)
  err=sorted({(x,y) for x,y in b if 0<=y<2*d}^({(0,d)} if bool(a)!=bool(c) else set()))
  if err:print(a,c,'birth',len(err),err[:6])
  if bool(a)!=bool(c):
   diff=part(h,d)^states[2 if a else 1]
   if diff:print(a,c,'patch',len(diff),sorted(diff,reverse=True)[:6])
if __name__=='__main__':
 for k in range(2,9):probe(2**k,2**k-1)
