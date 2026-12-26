from math import gcd
from multiprocessing import Pool
from collections import Counter
def classify(m):
 s=Counter();examples={}
 for d in range(1,2*m+1):
  u=d;v=w=m*m;D=m;k=v+d
  if (2*v)%d==0:continue
  prev=0;first=0;B=0
  for i in range(1,7):
   b=2*v//u+1
   if b*(b*u-2*v)>w:b-=1
   if 2*v==b*u:
    g=gcd(u,w);A=u//g;C=w//g
    Q=b*b//gcd(b*b,C);den=C//gcd(b*b,C)
    assert gcd(A,C)==1 and b*b*u%w!=0
    div=den
    while (g:=gcd(div,b))>1:div//=g
    for key in ['survives' if prev<B*B else 'excluded', 'prior-survives' if first and prev<B*B else 'prior-fails' if first else 'single-survives' if prev<B*B else 'single-fails','all','early' if first else 'first','shared' if div==1 else 'foreign','square' if C%(prev*prev)==0 else 'nonsquare','small' if A<=b else 'large','unit' if A==1 else 'nonunit','prev' if gcd(den,prev)>1 else 'other']:
     s[i,key]+=1
     examples.setdefault((i,key),(k,d,b,prev,A,C,den,B))
    first=i
   B=w//gcd(w,2*b*v)
   prev=b
   u,v,w,D=w+b*(2*v-b*u),b*(b*u-v),b*b*u,b*D
 return s,examples
if __name__=='__main__':
 with Pool(6) as p:
  c=Counter();e={}
  for s,x in p.imap(classify,range(1,2201),chunksize=12):
   c.update(s)
   for i,r in x.items():e.setdefault(i,r)
 for i in sorted(c):print(i,c[i],e[i])
