from tiles import *
from layers import step
for start in [{0},{0,8}]:
 a=[start,set(),set(),set()]
 for row in [[[1],[2],[],[2]],[[2],[],[4],[]],[[1,3],[4],[3,5],[2,4,6]],[[4],[],[],[]]]:
  a=step(a)
  for bits,ds in zip(a,row):
   expected=set()
   for x,d in product(start,ds):expected^={x-d,x+d}
   assert bits==expected
T=build()
b,h=advance({(0,0)},set())
assert [hm(h,y) for y in range(32)]==T[1,0]
mask=[1401,750,1937,1774]
for a in [1,2]:
 for c in [1,2]:
  for y,v in enumerate(T[a,c]):assert v%1024==mask[y%4]%1024
 for y,v in enumerate(T[a,0][:14]):assert v%1024==mask[y%4]%1024
 assert T[a,0][14:20]==[2037,2046,2045,2042,2036,2024]
# Independent computation of the first six descending strips. Unbounded x.
B={(0,0)}
H={(-i,y) for y in range(-16,4) for i in range(11) if T[1,0][16+y]>>i&1}
for s in range(1,7):
 def count(x,y):return sum((x+i,y+j) in B for i,j in K)
 N={(x+i,y+j) for x,y in B for i,j in K if y+j<=2-2*s}
 B,H={p for p in N-H-B if count(*p)==1},H|B|N
 A,L,C=[{x for x,y in B if y==i-2*s} for i in range(3)]
 print(s,sorted(A),sorted(L),sorted(C))
 if s==4:assert (A,L,C)==({4},set(),{-6,-2})
 if s==5:assert A=={3,5} and L=={2,6} and -7 in C
 if s==6:assert not L
