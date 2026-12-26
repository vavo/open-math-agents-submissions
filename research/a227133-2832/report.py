from pathlib import Path
from hashlib import sha256
def audit(sources):
 totals={};summed=0
 for k,s in sources:
  data=Path('receipt'+k).read_text().splitlines()
  assert data[1].split()[0]==sha256(Path(s+'.cpp').read_bytes()).hexdigest()
  assert data[-2]=='EXIT 0' or (k=='H' and data[-2]=='EXIT 124')
  for l in data:
   if l.startswith('B '):
    d,i,n,v=map(int,l.split()[1:])
    assert (d,i)not in totals and v>=n
    totals[d,i]=n;summed+=v
   assert not l.startswith('WIN')
 assert set(totals)=={(d,i)for d in (2,3)for i in range(64)}
 assert sum(totals[3,i]for i in range(64))==454954
 assert all(totals[2,i]==14216 for i in range(64))
 print('complete',len(totals),summed)
if __name__=='__main__':
 audit([('H','heavy')]+([('F','finish')]if Path('receiptF').exists()else []))
