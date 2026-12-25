import re
from pathlib import Path
s=Path('receipt4').read_text()
assert 'EXIT 0' in s
rows=re.findall(r'^(\d+) d(\d+) b(\d+) H(\d+) eq(\d+) mov(\d+) mask=([a-f0-9]+) ret=(\d+)',s,re.M)
assert len(rows)==131
old={int(i):tuple(map(int,(c,t,h))) for i,c,t,h in re.findall(r'i=(\d+) diag=(\d+) base=\d+ count=(\d+) height=(\d+)',Path('receipt2').read_text())}
table=[]
for i,c,b,h,eq,mov,mask,t in rows:
 i,c,b,h,t=map(int,(i,c,b,h,t))
 assert old[i]==(c,t,h)
 mask=int(mask,16)
 f=lambda z: (z^(z+1)).bit_length()-1
 table.append((i,c,b,h,f(mask),f(mask|(1<<c if b==c else 0)),mask))
print('i D B H prefix leading_with_self mask')
print(*table[:17],sep='\n')
for name,test in [('B>D',lambda i,c,b,h,p,q,z:b>c),('P>B',lambda i,c,b,h,p,q,z:p>b),('P<B',lambda i,c,b,h,p,q,z:p<b),('D=B',lambda i,c,b,h,p,q,z:b==c),('prefix>D',lambda i,c,b,h,p,q,z:q>c),('prefix<D',lambda i,c,b,h,p,q,z:q<c)]:
 a=[x for x in table if test(*x)]
 print(name,len(a),a[:4],a[-3:])
print('B',','.join(str(x[2]) for x in table))
