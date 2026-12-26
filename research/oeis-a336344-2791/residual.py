from cylinder import *
R=[109,173,234,359,373,484,734,773,973]
M=186624000
def choices(M,R):
 sets={r:[] for r in R}
 for w,u,p,a in sorted(forms(M)):
  for r in sets:
   n=r%w+3*w
   k,b=divmod(n*u+a,p)
   if not b and math.gcd(n,k)==1 and k<=n and not D(n,k):sets[r].append((w,u,p,a))
 return sets
if __name__=='__main__':
 for b in [1,2,3,4,5,7,8,9,16,25,27,49,125]:
  q=choices(M*b,[121794+186624*r+i*M for r in R for i in range(b)])
  print(b, [sum(bool(q[121794+186624*r+i*M]) for i in range(b)) for r in R],flush=True)
