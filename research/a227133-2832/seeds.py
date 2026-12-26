from verify import *
def decode(s):
 return {(i%14,i//14)for i,v in enumerate(s) if v=='1'}
def encode(S):return ''.join('1' if (i%14,i//14) in S else '0' for i in range(196))
def orbit(S):
 for _ in range(4):
  yield S
  yield {(y,x)for x,y in S}
  S={(13-y,x)for x,y in S}
def collect(name):
 base={tuple(p)for p in json.load(open('certificate'))['points']}
 pool={encode(base)}
 keys={min(map(encode,orbit(base)))}
 for l in open(name):
  if not l.startswith('S '):continue
  _,lane,i,n,s=l.split(); S=decode(s)
  assert len(S)==113 and len(squares(S))==int(n)
  if int(n)==0:
   print('WIN',lane,i);json.dump({'points':sorted(S)},open('winner','w'));return
  x,y,d=squares(S)[0]
  for a in (x,x+d):
   for b in (y,y+d):
    T=S-{(a,b)}
    assert not squares(T)
    k=min(map(encode,orbit(T)))
    if k not in keys:
     pool.add(k);keys.add(k)
 print('112 orbits',len(keys))
 open('seeds','w').write(encode(base)+'\n'+'\n'.join(sorted(pool-{encode(base)})))
if __name__=='__main__':collect('receiptP')
