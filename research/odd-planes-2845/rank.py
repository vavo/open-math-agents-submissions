from collections import defaultdict
from itertools import combinations
def check(b):
 n=len(b)
 p=next(p for p in range(1+n,20000,n) if all(p%i for i in range(2,int(p**.5)+1)))
 z=next(z for z in range(2,p) if pow(z,n,p)==1 and all(pow(z,t,p)!=1 for t in range(1,n)))
 s=[i for i,x in enumerate(b) if x=='1']
 d=defaultdict(list)
 for i,j in combinations(s,2):d[(i+j)%n].append((i,j))
 assert all(len(a)%2==0 for a in d.values())
 # chord from i to j in C is 2 i sin(pi (j-i)/n) exp(pi i(i+j)/n).
 r=[{},{}]
 for a in d.values():
  if len(a)!=2:continue
  for k,e in enumerate([1,-1]):
   row=dict.fromkeys(s,0)
   for f,(i,j) in zip((1,-1),a):
    t=f*pow((pow(z,j,p)-pow(z,i,p))%p,-1,p)*(-e)**((i+j)//n)
    row[i]=t;row[j]=e*t
   for j,c in r[k].items():
    t=row[j]
    row={x:(y-t*c[x])%p for x,y in row.items()}
   for j,t in row.items():
    if t%p:
     r[k][j]={x:y*pow(t,-1,p)%p for x,y in row.items()};break
 print(b,p,z,*[len(m) for m in r])
for l in open('bases'):
 s=l.split()
 if s and len(s[0])>=8 and set(s[0])==set('01'):check(s[0])
