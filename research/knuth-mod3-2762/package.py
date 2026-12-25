from pathlib import Path
import hashlib
log=Path('rec4').read_text()
assert 'EXIT 0' in log and hashlib.sha256(Path('cross.cpp').read_bytes()).hexdigest() in log
t=[sum((x.bit_count()%3==r)<<x for x in range(128)) for r in range(3)]
out=[]
for line in log.splitlines():
 if not line.startswith('end '): continue
 _,r,errors,count,*gates=line.split()
 r=int(r)
 x=[sum((j>>i&1)<<j for j in range(128)) for i in range(7)]
 assert len(gates)==15-(r==2)
 for g in gates:
  a,b,f=map(int,g.split(','))
  u,v=x[a],x[b]
  x.append(u^v if f==4 else (~u if f&1 else u)&(~v if f&2 else v))
 d=((x[-1]^t[r])%2**128).bit_count()
 assert min(d,128-d)==int(errors)
 out.append((r,int(errors),int(count)))
assert len(out)==6
print(sum(v for _,_,v in out),[min(e for b,e,_ in out if b==r) for r in range(3)])
