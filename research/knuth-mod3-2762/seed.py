from itertools import combinations
def gate(a,b,f):
 return a^b if f==4 else (~a if f&1 else a)&(~b if f&2 else b)
x=[sum((j>>i&1)<<j for j in range(128)) for i in range(7)]
seeds=[]
for filename,offset in [('enc3',[0,1,2,7,8,9,10]),('enc4',[3,4,5,6,11,12,13,14,15,16,17])]:
 for line in open(filename):
  for item in line.split()[5:]:
   a,b,f=map(int,item.split(','))
   a,b=offset[a],offset[b]
   seeds.append((a,b,f))
   x.append(gate(x[a],x[b],f))
print(seeds)
z=[9,10,16,17]
mask=(1<<128)-1
def dfs(k):
 for a,b in combinations(z,2):
  if len(z)>4 and b!=z[-1] and k==1:continue
  for f in range(5):
   v=gate(x[a],x[b],f)&mask
   if v in (t,mask^t):
    return [(a,b,f)]
   if k>1 and v and v!=mask and not any(v in (x[i]&mask,~x[i]&mask) for i in z):
    z.append(len(x));x.append(v)
    p=dfs(k-1)
    z.pop();x.pop()
    if p:return [(a,b,f)]+p
for r in (2,0,1):
 t=sum((j.bit_count()%3==r)<<j for j in range(128))
 print(r,dfs(5-(r==2)),flush=True)
