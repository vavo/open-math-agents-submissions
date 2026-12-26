from pathlib import Path
import hashlib
s=Path('receipt3').read_text().strip().splitlines()
assert s[-2]=='EXIT 0' and s[1].split()[0]==hashlib.sha256(Path('joinlifts.cpp').read_bytes()).hexdigest()
assert Path('job3').read_text().strip()+'.cpp' in s[1]
for l in s:
 if ' final ' in l:
  miss=list(map(int,l.split(':')[1].split()))
  assert len(set(miss))==len(miss)==int(l.split()[2])
print('verified',s[0],s[-1])
