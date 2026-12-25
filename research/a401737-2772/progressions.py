from pathlib import Path
import re
d={int(i):int(c) for i,c in re.findall(r'i=(\d+) diag=(\d+).*FAIL',Path("receipt2").read_text())}
runs=[]
for a in d:
 for b in d:
  s=b-a
  if s<=0 or a-s in d:continue
  p=[a,b]
  while p[-1]+s in d:p.append(p[-1]+s)
  runs.append(p)
print(len(d),"rows",d)
print("maximal APs",sorted(runs,key=len,reverse=True)[:6])
