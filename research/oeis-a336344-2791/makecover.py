from build import *
import json
allrows={}
num=0
for b in [8,27,125,343]:
 rs=rows(b);allrows.update(rs)
entries=[]
for (w,r),(u,p,a) in sorted(allrows.items()):
 n=3*w+r;k=(n*u+a)//p
 assert k*p==n*u+a and 0<k<n and not D(n,k) and math.gcd(n,k)==1
 entries.append((n,k,p,u,abs(a)))
json.dump(entries,open('entries.json','w'))
with open('Table.lean','w') as f:
 print('import Cover\nnamespace Families\nset_option maxRecDepth 4000\nset_option maxHeartbeats 1000000',file=f)
 names=[]
 for i in range(0,len(entries),32):
  nm='part'+str(i//32);names.append(nm)
  s=','.join('⟨'+','.join(map(str,e))+'⟩' for e in entries[i:i+32])
  print('def '+nm+' : List Entry := ['+s+']',file=f)
  print('theorem '+nm+'_valid : '+nm+'.all Entry.valid = true := by decide +kernel',file=f)
 print('def table := '+' ++ '.join(names),file=f)
 print('theorem joinOK {a b : List Entry} (ha : a.all Entry.valid = true) (hb : b.all Entry.valid = true) : (a ++ b).all Entry.valid = true := by rw [List.all_append,ha,hb]; rfl',file=f)
 term=names[0]+'_valid'
 for name in names[1:]:term='(joinOK '+term+' '+name+'_valid)'
 print('theorem ok : table.all Entry.valid = true := '+term,file=f)
 print('theorem families (x : ℕ) (hx : Covered table x) : Has x := lift table ok x hx',file=f)
 print('#print axioms families\nend Families',file=f)
print(len(entries),max(n for n,*_ in entries))
