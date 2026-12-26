from math import gcd,isqrt
import sys
def enum(N):
 for i in range(1,N+1):
  for j in range(i%2+1,i,2):
   if gcd(i,j)>1:continue
   a=i*i-j*j;b=2*i*j
   yield (a+b,abs(a-b))
if __name__=='__main__':
 s=sorted(enum(int(sys.argv[1])))
 for i,(a,b) in enumerate(s):
  for c,d in s[:i]:
   y=(a*d)**2+(b*c)**2
   if 2*isqrt(y//2)**2==y:print(a,b,c,d)
