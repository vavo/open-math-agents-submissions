from itertools import combinations
s=[i for i,x in enumerate(open('bases').readlines()[4]) if x=='1']
q=17
n=len(s)-3
E=[[] for _ in range(16)]
for i,j in combinations(range(len(s)),2):
 r=[0]*n
 t=pow(pow(3,s[j],q)-pow(3,s[i],q),-1,q)
 if i>=3:r[i-3]=(-t)%q
 if j>=3:r[j-3]=t
 E[(s[i]+s[j])%16].append(tuple(r))
def sub(x,y,t):return tuple((a-b*t)%q for a,b in zip(x,y))
count=0
def visit(m):
 global count
 count+=1
 if len(m)==n:return False
 best=None
 for d in E:
  odd=set()
  for r in d:
   for j,v in m.items():r=sub(r,v,r[j])
   odd.symmetric_difference_update({r})
  if odd and (not best or len(odd)<len(best)):best=odd
 if not best:return True
 a=best.pop()
 for b in best:
  c=sub(a,b,1)
  j=next(i for i,t in enumerate(c) if t)
  r=tuple(t*pow(c[j],-1,q)%q for t in c)
  if visit(m|{j:r}):return True
 return False
print('n=16 residue survives',visit({}),'nodes',count)
