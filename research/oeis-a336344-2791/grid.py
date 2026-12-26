from ortho import *
import json
E=json.load(open('entries.json'))
with open('Grid.lean','w') as f:
 def emit(s):print(s,file=f)
 emit('import Progression\nnamespace Families\nset_option maxRecDepth 4000')
 for r in R:
  for b in [8,27,125,343]:
   slots=[None]*b
   for n,k,p,u,h in E:
    w=2*u*p**2*h*(h//math.gcd(2*u*p,h))**2;g=math.gcd(M,w)
    q=w//g;d=n-121794-186624*r
    if b%q or d%g:continue
    a=(d//g*pow(M//g,-1,q))%q
    for i in range(a,b,q):
     if slots[i] is None:slots[i]=(n,k,p,u,h)
   bad=[i for i,e in enumerate(slots) if e is None]
   name=f'r{r}b{b}'
   emit('def '+name+' : List Entry := ['+','.join('⟨'+','.join(map(str,e or [0]*5))+'⟩' for e in slots)+']')
   emit(f'theorem cert{name} : checks {r} {b} {bad} 0 {name} = true := by decide +kernel')
   emit(f'theorem use{name} : admits {r} {b} {bad} := applyTable _ _ _ {name} (by decide) cert{name}')
 emit('#print axioms user973b343\nend Families')
