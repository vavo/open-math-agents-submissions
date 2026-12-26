from pathlib import Path
from trace import build
import hashlib
txt=Path('receiptR').read_text()
assert txt.split()[6]==hashlib.sha256(Path('zorach.cpp').read_bytes()).hexdigest()
assert 'EXIT 0' in txt and 'unresolved' not in txt
a=list(map(int,txt.split('starts ')[1].splitlines()[0].split()))
assert len(a)==22500
assert a[:1800]==[x for n,m,x,b in build(1800)]
r=[tuple(map(int,l.split())) for l in Path('sequence').read_text().splitlines()]
assert [a[i] for i in range(151)]==[r[i*(i+1)//2][1] for i in range(151)]
print('digest and all local row starts match',len(a))
