from pathlib import Path
from hashlib import sha256
import datetime
for i,src,rc in [(3,'mass.cpp',132),(4,'strict.cpp',0)]:
 rows=Path('receipt'+str(i)).read_text().strip().splitlines()
 job=Path('job'+str(i)).read_text().strip()
 assert rows[-2]=='EXIT '+str(rc)
 assert rows[1].split()==[sha256(Path(src).read_bytes()).hexdigest(),'../'+job+'.cpp']
 def when(t):return datetime.datetime.strptime(t,'%a %b %d %H:%M:%S UTC %Y')
 print(job,rc,when(rows[-1])-when(rows[0]))
rows=[r for r in rows if 'n=1048576 ' in r]
assert len(rows)==12
for row in rows:
 d=dict(w.split('=') for w in row.split()[1:])
 assert int(d['G'])<=int(d['near'])
