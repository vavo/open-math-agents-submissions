from pathlib import Path
hist=Path('receiptH').read_text().splitlines()
assert not any(l.startswith('WIN')for l in hist)
assert any(l.startswith('EXIT 124')for l in hist)
assert any(l.startswith('R 3 454954 909824 ')for l in hist)
done={int(l.split()[2])for l in hist if l.startswith('B 2 ')}
assert all(int(l.split()[3])==14216 for l in hist if l.startswith('B 2 '))
print('Complete',len(done),'remaining',64-len(done))
s=Path('heavy.cpp').read_text().replace('for(int where:{3,2})','for(int where:{2})')
s=s.replace('long long visits=0;', 'if(('+str(sum(1<<v for v in done))+'ULL>>i)&1)continue;\n   long long visits=0;')
s=s.replace('counted==64*14216','counted=='+str(64-len(done))+'*14216')
Path('finish.cpp').write_text(s)
