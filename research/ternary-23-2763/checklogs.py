from pathlib import Path
from collections import Counter
import hashlib
def data(name,prefix):
 return [list(map(int,s.split()[1:])) for s in Path(name).read_text().splitlines() if s.startswith(prefix+' ')]
def verify(f4,f5,f6,fa):
 reps=[tuple(map(int,line.split())) for line in open("representatives")]
 assert len(reps)==len(set(reps))==49
 a,b,c=data(f4,'done'),data(f5,'done'),data(f6,'done')
 d=data(fa,'complete')
 assert not any('WITNESS' in Path(f).read_text() or 'FOUND' in Path(f).read_text() for f in [f4,f5,f6,fa])
 assert len(a)==40 and len(b)==9 and len(c)==4 and len(d)==53
 assert {tuple(r[:3]) for r in a}|{(*r[:2],0) for r in b}==set(reps)
 assert sorted(r[0] for r in c)==list(range(4))
 assert all(r[-1]==0 for r in a+b+c+d)
 assert all(r[-2]==0 for r in a)
 assert all(r[r[0]]==0 for r in d)
 assert Counter((4,r[3]) for r in a)+Counter((5,r[2]) for r in b)==Counter((r[0],r[1]) for r in d if r[0]!=6)
 assert sorted(r[1] for r in c)==sorted(r[2] for r in d if r[0]==6)==[56,361,403,593]
 assert data(fa,'covered')==[[i] for i in range(4)]
 assert len(Path('radii').read_text().splitlines())==40
 assert all(x.endswith(' 9') for x in Path('radii').read_text().splitlines())
 print('Both searches exclude all three extensions. Radius 9 in all 40 cases.')
if Path('wide4.out').exists():verify('wide4.out','wide5.out','wide6.out','audit.out')
else:
 for f,p in [('e6','wide4'),('e7','wide5'),('e8b','wide6'),('early9','audit')]:
  s=Path(f).read_text()
  assert 'EXIT 0' in s and hashlib.sha256(Path(p+'.cpp').read_bytes()).hexdigest() in s
 verify('e6','e7','e8b','early9')
