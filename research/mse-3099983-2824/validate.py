import json,hashlib
from pathlib import Path
rows=Path('receiptR').read_text().splitlines()
assert rows[1].split()[0]==hashlib.sha256(Path('search.cpp').read_bytes()).hexdigest()
assert rows[-2]=='EXIT 0' and rows[-3]=='END 541 924785400'
assert len(rows)==2710
ids=set()
hits=[0]*7
for i in range(2,len(rows)-3,5):
 lab,num,*c=rows[i].split()
 assert lab=='G' and int(num) not in ids and int(c[0])==(43**4-1)//2
 ids.add(int(num))
 hits=[a+int(b) for a,b in zip(hits,c)]
 assert c[-1]=='4'
 assert set(rows[i+1:i+5])=={'P '+num+' '+' '.join(str(int(t==j)) for t in range(4)) for j in range(4)}
assert ids==set(range(541))
print(hits)
