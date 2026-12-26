from seeds import *
def key(S):return min(map(encode,orbit(S)))
A={key(decode(s)) for s in open('reachable')}
B={}
for l in open('receiptS'):
 if not l.startswith('S '):continue
 _,lane,n,i,s=l.split()
 S=decode(s)
 assert len(S)==int(n) and not squares(S)
 if int(n)>112:
  json.dump({'points':sorted(S)},open('winner','w'));print('WIN',lane,n)
 B.setdefault(int(lane)//3,set()).add(key(S))
print(len(A),[(k,len(v),len(v-A))for k,v in B.items()])
new=set.union(*B.values())-A
open('others','w').writelines(s+'\n' for s in sorted(new))
print('new',len(new))
