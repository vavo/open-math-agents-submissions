from seeds import *
def norm(T):
 return min(encode(T),encode({(x,13-y)for x,y in T}))
def project(S):
 for T in orbit(S):
  yield norm({(x,y) for x,y in T if x%2==0})
def change(s):
 S=decode(s)
 for i in range(0,14,2):
  for j in range(14):
   T=S^{(i,j)}
   if (i,j) in S or not squares(T):yield norm(T)
if __name__=='__main__':
 R={k for s in open('C5')for k in project(decode(s))}
 print(len(R),flush=True)
 open('strips','w').writelines(s+'\n'for s in sorted(R))
 V={u for s in R for u in change(s)}-R
 print(len(V))
 open('wider','w').writelines(s+'\n'for s in sorted(V))
