# Explicit mex by scalar rectangle tests in normalized coordinates.
examples=[(136,97,178,304,162),(150,110,285,380,35),
          (281,490,659,703,276),(351,197,458,834,396)]
N=max(k for m,l,j,k,t in examples)
p=[[0]*(N+1) for _ in range(6)]
for n in range(1,6):
 for k in range(1,N+1):
  forbidden={p[r][k]+p[n][t]-p[r][t] for r in range(n) for t in range(k)}
  p[n][k]=next(v for v in range(n*k+1) if v not in forbidden)
def hits(n,k,v):
 return [(r,t) for r in range(n) for t in range(k) if v+p[r][t]==p[r][k]+p[n][t]]
for m,l,j,k,t in examples:
 z=p[4][k]
 assert m not in p[5][:k+1] and min(p[5][x] for x in (l,j,k))>m
 assert hits(5,j,m)==[(2,l)] and hits(5,k,m)==[(4,j)]
 assert z<p[4][j] and hits(4,j,z)==[(2,t)]
 print(m,l,j,k,t,"p4(t),z",p[4][t],z,"p5(l,j,k)",*(p[5][x] for x in (l,j,k)))
