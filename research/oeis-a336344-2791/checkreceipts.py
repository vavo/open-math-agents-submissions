from pathlib import Path
from hashlib import sha256
import datetime
total=0
for i,name in enumerate(['binary','sieve'],1):
 s=Path('receipt'+str(i)).read_text().strip().splitlines()
 assert s[-2]=='EXIT 0'
 assert s[1].split()[0]==sha256(Path(name+'.cpp').read_bytes()).hexdigest()
 assert Path('job'+str(i)).read_text().strip()+'.cpp' in s[1]
 def when(t):return datetime.datetime.strptime(t,'%a %b %d %H:%M:%S UTC %Y')
 sec=(when(s[-1])-when(s[0])).total_seconds();total+=sec
 print(name,sec,len(s)-4)
print(total,total*1.44/3600)
