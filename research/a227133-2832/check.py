from seeds import *
from collections import Counter
S=decode(open('karpov').read().strip())
for d in range(1,8):
 f='C'+str(d)
 if not __import__('os').path.isfile(f):break
 L=[decode(l.strip())for l in open(f)]
 if not L:break
 for T in L:assert len(T)==112 and not squares(T)
 U=set.union(*L);I=set.intersection(*L)
 print(d,len(L),len(U),len(I),max(len(T-S) for T in L),min(len(T-S)for T in L if encode(T)in open('others').read())if d>1 else 0)
print('others in orbit',len(set(open('others'))&{encode(T)+'\n' for T in L}))
