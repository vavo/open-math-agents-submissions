from math import gcd,isqrt
N=2_000_000
slopes=sorted((a*a+b*b,a,b)for a in range(1,isqrt(N)+1)for b in range(isqrt(N-a*a)+1)if isqrt(a*(a+240*b))**2==a*(a+240*b) and gcd(a,b)==1)
def only(n):
 return sorted({c for c,a,b in slopes if c<=n for d in range(1,isqrt(n//c)+1) for x in range(1+isqrt(isqrt(n-c*d*d))) if isqrt(n-c*d*d-x**4)**2==n-c*d*d-x**4})
if __name__=="__main__":
 for row in open('pod-result'):
  if row.startswith('M '):
   n=int(row.split()[-1]);print(n,only(n)[:8])
