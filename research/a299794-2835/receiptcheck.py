from pathlib import Path
import hashlib
for k,src,lo,hi,step in [('Q','fixed',60000000,400000000,5000000),('R','thin',400000000,2147483647,50000000)]:
 data=Path('receipt'+k).read_text().splitlines()
 assert data[1].split()[0]==hashlib.sha256(Path(src+'.cpp').read_bytes()).hexdigest()
 assert 'EXIT 0' in data
 slow=0
 for line in data[3:-2]:
  words=line.split()
  end=min(hi,lo+step)
  if k=='Q':assert words[0]==f'{lo+1}..{end}' and words[6]=='0'
  else:assert int(words[1])==end and words[9]=='0'
  slow+=int(words[4 if k=='Q' else 3])
  lo=end
 assert lo==hi
 print(k,len(data[3:-2]),slow)
