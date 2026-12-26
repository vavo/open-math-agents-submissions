def row(i,s):
 return sum(1<<j for j in range((i+1)//2,i+1) if not ((2*j-i)&(3*(i-j)+s)))
def mult(w,v):
 t=0
 while w:
  b=w&-w
  t^=v[b.bit_length()-1]
  w^=b
 return t
def piv(z):
 v={}
 for a in z:
  while a:
   p=a.bit_length()-1
   if p not in v:
    v[p]=a
    break
   a^=v[p]
 return [i for i in range(len(z)) if i not in v]
def build(n):
 S=[]
 for i in range(n):
  S.append(row(i,2)^mult((row(i+1,0)>>1)^(1<<i),S))
 return S
if __name__=='__main__':
 S=build(4096)
 T=S
 for k in range(1,13):
  print(k, [piv(T[:2**r])[0] for r in range(5,12)],piv(T)[:18],flush=True)
  T=[mult(x,T) for x in S]
