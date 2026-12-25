"""Verify residual exclusions from the signed cap search with integer arithmetic."""
from itertools import product
import ast
def certify(K):
 basis={}
 wc=[0]*13
 for x in product(range(3),repeat=7):
  if next((v for v in x if v),0)!=1:continue
  w=sum(bool(v) for v in x)+sum(sum(a*b[j] for a,b in zip(x,K))%3!=0 for j in range(5))
  assert 4<=w<=12
  wc[w]+=1
  if w!=4:continue
  v=[a*b%3 for i,a in enumerate(x) for b in x[i:]]
  for j in range(28):
   if not v[j]:continue
   if j not in basis:
    basis[j]=([b*v[j]%3 for b in v],x)
    break
   v=[(a-v[j]*b)%3 for a,b in zip(v,basis[j][0])]
 assert len(basis)==28
 return tuple(wc[4:]),[x for _,x in basis.values()]
if __name__=='__main__':
 n=0
 for line in open("early5"):
  if not line.startswith("excluded spectrum sample"):continue
  K=ast.literal_eval('[['+line.split('[[')[1].split(']]')[0]+']]')
  counts,minor=certify(K)
  assert str(counts) in line
  print(counts,len(minor));n+=1
 assert n==3
