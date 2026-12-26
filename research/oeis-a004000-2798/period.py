"""A004000 eventual digit-support period two. Build gapgraph.cpp first."""
import subprocess
from itertools import product
from functools import lru_cache
from math import gcd
from collections import defaultdict

def name(v):
 return ''.join(str(i+1) for i in range(9) if v>>i&1)

def graph(cap,inputs):
 rows=subprocess.check_output(['./gapgraph',str(cap),'9',*map(str,inputs)])
 return [tuple(map(int,l.split())) for l in rows.splitlines()]

G=graph(1,range(1,512))
@lru_cache(None)
def paths(s):
 if len(s)<2:return [(tuple((k,k) for k in s))]
 x,y=s[0],s[-1]
 return [((x,y),)+w for r in (s[1:],s[:-1],s[1:-1]) for w in paths(r)]
def shape(p,counts):
 ins=[0]*10;outs=[0]*10;carry=0;diff=[];used=set()
 for i,(x,y) in enumerate(p):
  ins[x]+=counts[i]
  if x!=y:ins[y]+=counts[i]
 rev=len(p)-(p[-1][0]==p[-1][1])
 for i in [*range(len(p)),*reversed(range(rev))]:
  x,y=p[i];s=x+y
  outs[(s+carry)%10]+=1
  carry=(s+carry)//10
  outs[(s+carry)%10]+=counts[i]-1
  if counts[i]==4 and i not in used:
   used.add(i)
   u=[0]*10;v=[0]*10;u[x]=1;u[y]=1
   v[(s+carry)%10]=1+(x!=y)
   if carry-outs[0]>=0: assert v[0]==0
   diff.append((u[1:],v[1:]))
 outs[1]+=carry
 return ins[1:],outs[1:],diff,carry-outs[0]
def masks(s):return ''.join(str(min(3,i)) for i in s)
@lru_cache(None)
def collect(m):
 s=tuple(i+1 for i,d in enumerate(m) if d!='0')
 out={}
 for p in paths(s):
  for c in product(*(range(1,min(4,min(int(m[x-1]),int(m[y-1]))+(m[x-1]==m[y-1]=='3'))+1)for x,y in p)):
   a,b,delta,w=shape(p,c)
   if w>=0 and masks(a)==m:out.setdefault((masks(b),w),[]).append((a,b,delta))
 return out
def moves(u,v,w):return collect(u).get((v,w),[])
def consistent(A,B):
 x=A[1];y=B[0];u=[v for _,v in A[2]];v=[w for w,_ in B[2]]
 # Ax=b with nonnegative variables. Eliminate dependent rows first.
 rows=[]
 for i in range(len(x)):
  row=[c[i]for c in u]+[-c[i]for c in v]+[y[i]-x[i]]
  for j,r in rows:
   if row[j]:row=[a*r[j]-b*row[j] for a,b in zip(row,r)]
  g=gcd(*row[:-1])
  if not g:
   if row[-1]:return False
   continue
  if row[-1]%g:return False
  j=next(k for k,t in enumerate(row) if t)
  if row[j]<0:g=-g
  row=[t//g for t in row]
  if min(row[:-1])>=0 and row[-1]<0:return False
  rows.append((j,row))
 for i in reversed(range(len(rows))):
  j,r=rows[i]
  for k in range(i):
   v0,a=rows[k]
   if a[j]:
    b=[t*r[j]-s*a[j] for t,s in zip(a,r)]
    if (not b[-1]%gcd(*b[:-1])) and (b[-1]>=0 or min(b[:-1])<0):rows[k]=(v0,b)
    else:return False
 return True
def pack(seq):
 m=len(seq);vec=[0]*(9*(m-1));p=[];a=[];b=[]
 for j,(u,v,e) in enumerate(seq):
  if j:a.extend(u)
  if j<m-1:b.extend(v)
  for x,y in e:
   w=vec.copy()
   if j:w[9*(j-1):9*j]=[-t for t in x]
   if j<m-1:w[9*j:9*(j+1)]=y
   p.append((None,w))
 return (None,b,p),(a,None,[])
def remove(E,F):
 n=0
 while E and F:
  x={i for i,j in E}&{j for i,j in F}
  y={j for i,j in E}&{i for i,j in F}
  e=[(i,j) for i,j in E if i in x and j in y]
  f=[(i,j) for i,j in F if i in y and j in x]
  if len(e)+len(f)==len(E)+len(F):return E,F
  E,F=e,f;n+=1
 return [],[]
def gen(z):
 return [(a,b,c,d) for a,b,k in z for c,d in enumerate(moves(a,b,k))]
def match(A,B):
 return [(i,j) for i,a in enumerate(A) for j,b in enumerate(B) if a[1]==b[0] and consistent(a[3],b[3])]
def prune(z,w):
 A,B=gen(z),gen(w)
 E,F=remove(match(A,B),match(B,A))
 if not E:return

 for k in range(3,7):
  def lift(A,B,E,F):
   a=E
   for p in range(2,k):
    b=[]
    for r in a:
     for i,j in (E if p%2 else F):
      if r[-1]!=i:continue
      s=r+(j,);rows=[(A if t%2==0 else B)[h][3] for t,h in enumerate(s)]
      if consistent(*pack(rows)):b.append(s)
    a=b
   return sorted(set((r[0],r[1]) for r in a))
  E,F=remove(lift(A,B,E,F),lift(B,A,F,E))
  if not E:return

 return [(A[i],B[j]) for i,j in E]
a={(u,v):k for u,v,k in G}
assert all(k+a.get((v,u),-10)<2 for u,v,k in G)
z=[(u,v)for u,v,k in G if k==1 and a.get((v,u),-1)==0]
t=3
def code(r):
 s=''.join(str((r//4**i)%4)for i in range(9))
 return sum(1<<j for j,b in enumerate(s) if b!='0'),s
adj=defaultdict(list)
allnodes=set(x for p in z for x in p)
check={*z,*[(b,a)for a,b in z]}
for i in sorted(allnodes):
 for line in subprocess.check_output(['./gapgraph','3','9',str(i)]).splitlines():
  v,w,k=map(int,line.split())
  j,s=code(w)
  if (i,j) not in check or '3' not in s:continue
  b,r=code(v)
  assert b==i
  if '3' in r:adj[i,j].extend((r,s,b-1) for b in range(3) if k>>b&1)
print(len(G),'edges,',len(z),'potential positive pairs')
count=0
for i,j in z:
 e=adj[i,j];f=adj[j,i]
 while e and f:
  al={u for u,v,k in e}&{v for u,v,k in f}
  bl={u for u,v,k in f}&{v for u,v,k in e}
  g=[(u,v,k)for u,v,k in e if u in al and v in bl]
  h=[(u,v,k)for u,v,k in f if u in bl and v in al]
  if (len(g),len(h))==(len(e),len(f)):break
  e,f=g,h
 if e and f:
  count+=1
  p,q=name(i),name(j)
  if max(k for _,_,k in e)+max(k for _,_,k in f)<=0:
   print(p,q,'bounded length')
   continue
  if (p,q)==('567','1234'):
   print(p,q,'pure tail')
   continue
  assert all(k>=0 for _,_,k in e) and all(k==0 for _,_,k in f)
  R=prune(e,f)
  if not R:
   print(p,q,'eliminated')
   continue
  if (p,q)==('23789','1267'):
   for A,B in R:
    x,y,d=A[-1]
    assert sum(y)==sum(x) or (sum(x)%2==1 and all(sum(v)%2==0 for v,w in d))
   print(p,q,'growth only at odd length')
   continue
  a,b={'467':(6,4),'4567':(6,4),'578':(7,3),'678':(7,4),'5678':(7,3),'6789':(7,4)}[p]
  for A,B in R:
   for row,r,t in [(A,a,b),(B,b,a)]:
    x,y,d=row[-1]
    assert y[t-1]>=2*x[r-1] and all(w[t-1]>=2*v[r-1] for v,w in d)
  print(p,q,'multiplicity doubles on each leg',a,b)
print(count,'pairs after truncation')
