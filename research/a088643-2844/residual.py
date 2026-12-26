from pairs import *
def residual(s):
 v=set(s);d={}
 for x in sorted(s,reverse=True):
  if x not in v:continue
  candidates=[y for y in v if y!=x and x+y in p]
  if not candidates:continue
  y=max(candidates)
  if max(z for z in v if z!=y and z+y in p)==x:
   v.remove(x);v.remove(y);d[x]=y;d[y]=x
 return v,d
def full(s):
 u=s;d={}
 while True:
  v,e=residual(u)
  if not e:return v,d
  u=v;d.update(e)
if __name__=='__main__':
 count=0
 for n in range(2,151):
  r,m,l=study(n)
  for j in range(n):
   o,t=full(r[j:])
   if len(o)>count:
    count=len(o);print(n,j,count,sorted(o),r[j:j+6],flush=True)
