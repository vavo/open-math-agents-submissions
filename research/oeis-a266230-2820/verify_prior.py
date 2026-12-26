from overlap import pairs,s
import re,json
def check(row,m,d):
 assert min(row)>=0 and min(row[0],row[4],row[7])>0
 for n in range(7):
  x,y,z=[sum(c*n**k for k,c in enumerate(t)) for t in [row[:4],row[4:7],row[7:]]]
  assert y**3+z**3-x*x==m+d*n
rows=[l.strip().split(']⟩')[0]+']⟩' for l in s.splitlines() if re.match(r'^    ⟨(\d+),(-?\d+),⟨',l)]
assert len(rows)==len(pairs)==350
bridges=0
for line,(d,m) in zip(rows,pairs):
 a,b,l,r,middle=json.loads(line.replace('⟨','[').replace('⟩',']'))
 assert (a,b)==(d,m) and len(l)==len(r)==10 and d>0
 check(l,m,-d)
 check(r,m+d*(len(middle)+1),d)
 for j,(x,y,z) in enumerate(middle):
  assert min(x,y,z)>0 and y**3+z**3-x*x==m+(j+1)*d
  bridges+=1
print('verified',len(rows)*2,bridges)
