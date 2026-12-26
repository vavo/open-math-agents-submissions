from residual import *
def witness(n):
 for k in range(3,n,2):
  if math.gcd(n,k)==1 and not D(n,k):return k
with open('Initial.lean','w') as f:
 def emit(s):print(s,file=f)
 emit('import Starts\nnamespace Families\nset_option maxRecDepth 8000')
 for r in R:
  N=121794+186624*r
  L=list(map(witness,range(N,246550767810,M)))
  print(r,len(L),max(L))
  emit(f'def init{r} : List ℕ := {L}')
  emit(f'theorem start{r} : firsts (base {r}) top init{r} = true := by decide +kernel')
 emit('#print axioms start973\nend Families')
