from math import isqrt, gcd
from collections import Counter
from multiprocessing import Pool
from pathlib import Path
import hashlib
def check(row):
 B,A,t,q,L,D=map(int,row.split())
 c=isqrt(q*(q+4)//D)
 assert c*c*D==q*(q+4) and q*(t*B+(t+1)*A)==t*t*(A+2*B) and gcd(A,B)==1
 total=Counter()
 for j in range(1,isqrt(((L+1)**2-1)//D)+1):
  total['starts']+=1
  k=D*j*j;m=isqrt(k)
  u=k-m*m;v=w=m*m;f=m
  if 2*v%u==0:
   total['early']+=1
   continue
  for i in range(1,257):
   b=(v+isqrt(k*f*f))//u
   if b>L:
    total['crossed']+=1
    total['depth',i]+=1
    break
   if A*w==2*B*b*v:
    print('match',k,i,B,A,t,q,b,flush=True)
    total['matched']+=1
   u,v,w,f=w+b*(2*v-b*u),b*(b*u-v),b*b*u,b*f
  else:
   total['unresolved']+=1
   print('unresolved',row,k,flush=True)
 return total
if __name__=='__main__':
 data=Path('../solexact233592-1798256315/result.txt').read_bytes()
 print('input',hashlib.sha256(data).hexdigest(),flush=True)
 rows=data.decode().splitlines()[2:-3]
 assert len(rows)==121054
 with Pool(6) as p:
  total=Counter()
  for c in p.imap_unordered(check,rows,chunksize=12):total.update(c)
 print(total)
 assert total['early']+total['crossed']==total['starts'] and total['matched']==0
