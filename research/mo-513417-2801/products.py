from audit import *
def inverse(p):
 return tuple(-v for v in action(lab(p),p))
def reps(left):
 def mul(a,b):return times(a,b) if left else times(b,a)
 return sorted({min(tuple(sorted(mul([inverse(p)],a))) for p in a) for a in list(roots)+invs})
def encode(a):
 return ' '.join(str(i) for p in a for i in p)
a,b=reps(True),reps(False)
print('classes',len(a),len(b),'height',max(abs(i) for s in a+b for p in s for i in p))
Path('factors').write_text(f'{len(a)} {len(b)}\n'+'\n'.join(map(encode,a+b))+'\n')
def rep(a):
 out=[]
 for p in a:
  t=times([inverse(p)],a)
  for b in ((0,0,0),(1,1,0),(0,1,1),(1,0,1)):
   c=times(times([b],t),[inverse(b)])
   d=tuple(-2*(min(x[i] for x in c if action(lab(x),(1,1,1))[i]<0)//4) for i in range(3))
   out.append(tuple(sorted(times(times([d],c),[inverse(d)]))))
 return min(out)
a=sorted({rep(k) for k in list(roots)+invs})
print('double classes',len(a),'height',max(abs(i) for s in a for p in s for i in p))
Path('double').write_text(f'{len(a)}\n'+'\n'.join(map(encode,a))+'\n')
