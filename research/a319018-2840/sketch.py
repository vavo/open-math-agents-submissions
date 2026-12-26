from wall import *
def free(b,x,y):
 a=fold(x,y)
 return a not in b and not any(v in b for v in near(a))
def edges(d,b,ax,di):
 r=[]
 for x in range(d-ax-5,2*d-ax+1):
  for y in range(max(1,3*d-di-3-x) if x<=2*d-ax-2 else 1,min(x,3*d-di-x+1)):
   if not free(b,x,y):continue
   for u,v in near((x,y)):
    if not v or u==v:continue
    if (u>2*d-ax or u+v>3*d-di) and free(b,u,v):
     r.append(((x-2*d,y-d),(u-2*d,v-d)))
 return r
if __name__=='__main__':
 d=64;b=actual(d)
 for ax in range(1,16):
  print(ax,sorted([(len(edges(d,b,ax,di)),di) for di in range(1,17)])[:3])
 for x in range(0,-15,-1):
  print(x,''.join(str(d-b[x+2*d,y]) if (x+2*d,y) in b else '.' if not free(b,x+2*d,y) else ' ' for y in range(0,80)))
