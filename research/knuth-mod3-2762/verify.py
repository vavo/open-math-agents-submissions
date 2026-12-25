from itertools import product,permutations
def code(m):
 return [{x for x,d in enumerate(m) if d==r}for r in range(3)]
def sameedge(x,y):return x^y in (1,2)
total=0
for m in product(range(4),repeat=4):
 c=code(m)
 if not all(c):continue
 ds=[d for d in range(3) if len(c[(d+1)%3])==len(c[(d+2)%3])==1]
 for k in range(3,9):
  for n in range(k+2,k+8):
   for r in range(3):
    F=lambda n,r:3*n-5-int((n+r)%3==0)
    tests=[]
    for d in ds:
     first,second=next(iter(c[(d+2)%3])),next(iter(c[(d+1)%3]))
     t=2 if sameedge(first,second) else 3
     for x,z in product(range(2),range(4)):
      if m[z]==3:continue
      if t==2:
       i=first^second;j=3-i
       value=((z&j)==(first&j)) and ((z&i)==((first^(x*i))&i))
      else:value=all((z&i)==((first^(3*x))&i)for i in [1,2])
      assert value==((x+m[z])%3==(d-1)%3)
     tests.append(F(k+1,d-1)-t)
    lb=max(tests)
    d=max(ds,key=lambda i:len(c[i]))
    if len(ds)==3:
     d=(-k)%3;h=2
     assert lb>=3*k-4
    else:
     a,b=sorted(c[d])
     h=int(sameedge(a,b))
     x=next(iter(c[(d-1)%3]));y=next(iter(c[(d+1)%3]))
     assert any(sum(not(v[0]==v[1] and v[2]==v[3] or v[0]==v[2] and v[1]==v[3]) for v in [[(p>>j)&1 for p in (x,i,l,y)]for j in [0,1]])==h for i,l in permutations((a,b)))
    rp=(r-d+1)%3
    assert lb-h+F(n-k+2,rp)>=F(n,r),(m,k,n,r,d,lb,h)
    total+=1
print(total,'cases passed')
