from cross import *
M=set()
for s in open('C5'):
 A,B,C,D=blocks(decode(s))
 for U in (A|D, {(13-x,y)for x,y in B|C}):
  M.add(min(encode(T) for T in orbit(U) if all((x+y)%2==0 for x,y in T)))
print(len(M),Counter(v.count('1')for v in M))
open('pairs','w').writelines(s+'\n'for s in sorted(M))
