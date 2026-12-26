from pathlib import Path
from hashlib import sha256
import datetime
total=0
for i,(src,code) in enumerate([('trace.cpp',1),('trace.py',0),('classify.py',0),('barrier.py',0),('spacing.py',0),('reverse.cpp',134),('exact.cpp',0),('replay.py',0)],1):
 s=Path(('summary' if i in [6,7] else 'receipt')+str(i)).read_text().strip().splitlines()
 assert s[-2]=='EXIT '+str(code)
 assert s[1].split()[0]==sha256(Path(src).read_bytes()).hexdigest()
 job=Path('job'+str(i)).read_text().strip()
 assert job in s[1]
 def when(t):return datetime.datetime.strptime(t,'%a %b %d %H:%M:%S UTC %Y')
 sec=(when(s[-1])-when(s[0])).total_seconds();total+=sec
 print(job,sec,code)
print(total,total*1.44/3600)
