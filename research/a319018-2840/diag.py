from tiles import K,product,Counter
def advance(B,H,r,q):
 for t in range(1,q+1):
  adj=Counter((x+i,y+j) for x,y in B for i,j in K if x+y+i+j>=3*t-2*r)
  B,H={z for z,n in adj.items() if n==1 and z not in H and z not in B},{z for z in H|B|adj.keys() if sum(z)>=3*t-2*r}
 return {(x-q,y-2*q) for x,y in B},{(x-q,y-2*q) for x,y in H}
def check(q,r):
 assert 2*r<q
 def patch(H,j):return {(x-j,y+j) for x,y in H if abs(x-y-2*j)<=2*r}
 b,h=advance({(0,0)},set(),r,q)
 assert b=={(0,0),(q,-q)}
 states=[set(),patch(h,0),patch(h,q)]
 for a,c in product(range(3),repeat=2):
  M=states[a]|{(x+q,y-q) for x,y in states[c]}
  b,h=advance({(s,-s) for s,v in [(0,a),(q,c)] if v},M,r,q)
  assert {(x,y)for x,y in b if 0<=x-y-q<2*q}==({(q,-q)} if bool(a)!=bool(c) else set()),(q,a,c,b)
  if bool(a)!=bool(c): assert patch(h,q)==states[2 if a else 1],(q,a,c,len(patch(h,q)^states[2 if a else 1]))
 print('diagonal',q,2*r,flush=True)
if __name__=='__main__':
 for q in (8,16,32,64,128,256):check(q,q//2-1)
