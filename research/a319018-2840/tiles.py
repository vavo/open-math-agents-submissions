from collections import Counter
from itertools import product
from wall import K
def advance(B,H,width=10,steps=16):
 for t in range(1,steps+1):
  adj=Counter((x+i,y+j) for x,y in B for i,j in K if x+i>=2*t-width)
  off={z for z in adj if adj[z]==1 and z not in H and z not in B}
  H={z for z in H|B|adj.keys() if z[0]>=2*t-width}
  B=off
 return {(2*steps-x,y) for x,y in B},{(2*steps-x,y) for x,y in H}
def patch(H,y):
 return {(-x,t-y) for x,t in H if abs(t-y)<=10}
def hm(H,y):return sum(1<<x for x,t in H if t==y)
def build():
 b,h=advance({(0,0)},set())
 assert b=={(0,-16),(0,16)}
 states=[set(),patch(h,-16),patch(h,16)]
 table={}
 for a,c in product(range(3),repeat=2):
  S={(0,i) for i,j in [(0,a),(32,c)] if j}
  M=states[a]|{(x,y+32) for x,y in states[c]}
  b,h=advance(S,M)
  assert {(x,y) for x,y in b if 0<=y<32}==({(0,16)} if bool(a)!=bool(c) else set())
  if bool(a)!=bool(c):assert patch(h,16)==states[2 if a else 1]
  table[a,c]=[hm(h,y) for y in range(32)]
 return table
if __name__=='__main__':
 table=build()
 for a,row in table.items():print(a,[int(f'{n:011b}'[::-1],2)>>2 for n in row])
