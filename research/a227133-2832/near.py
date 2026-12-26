from seeds import *
def encode2(A):
 return min(encode(A),encode({(y,x)for x,y in A}),encode({(13-x,13-y)for x,y in A}),encode({(13-y,13-x)for x,y in A}))
def around():
 existing={s.strip()for s in open('pairs')}
 xs=set()
 for s in existing:
  S=decode(s)
  for i in range(14):
   for j in range(i%2,14,2):
    T=S^{(i,j)}
    if (i,j)in S or not squares(T):xs.add(encode2(T))
 xs-=existing
 print(len(xs))
 open('around','w').writelines(s+'\n'for s in sorted(xs))
if __name__=='__main__':around()
