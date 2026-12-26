from tri import *
from hashlib import sha256
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys
data=Path('receiptS').read_text().splitlines()
assert data[1].split()[0]==sha256(Path('rays.cpp').read_bytes()).hexdigest()
assert data[-2]=='EXIT 0' and data[-3]=='END 1014'
tr={tuple(map(int,l.split()[1:])) for l in data if l.startswith('T ')}
assert len(tr)==1014
for a,b,c in tr:
 assert 0<a<b<c and gcd(a,b,c)==1 and all(2*isqrt((x*x+y*y)//2)**2==x*x+y*y for x,y in combinations((a,b,c),2))
if __name__=='__main__':
 print(len(tr),Counter(len(str(t[2])) for t in tr))
 print(sorted(tr,key=max)[:10])
 print('max ratio gap factors',max(max(x//gcd(x,y),y//gcd(x,y)) for a,b,c in tr for x,y in [(a,b),(a,c)]))
