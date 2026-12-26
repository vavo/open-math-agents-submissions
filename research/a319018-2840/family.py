from pattern import groups
def expected(q,m):
 t=q*m
 f={(2*t,y*q) for y in range(1,m+1,2)}|{(x*q,(3*m-x)*q) for x in range(3*m//2+1,2*m)}
 if m==1:return f
 h=2 if q.bit_length()%2 else 4
 z=[(-6,2),(-2,h),(2,2)]
 for j in range(0 if m==3 else 4,m,8):
  for x,y in z:
   f.add((2*t-2*q+x,j*q+y))
   if j:f.add((2*t-2*q+x,j*q-y))
 for j in range(0,(m+1)//8):
  X=((3*m-5)//2+4*j)*q
  Y=((3*m-5)//2-4*j)*q
  for x,y in z[:2]:
   f.add((X+y,Y+x))
   if j:f.add((X+x,Y+y))
 return f
if __name__=='__main__':
 from wall import actual
 a=actual(1024)
 for q in (32,64,128,256,512):
  for m in (1,3,7,15,31):
   if q*m>=1024:continue
   f={p for p,t in a.items()if t==q*m}
   print(q,m,len(f),sorted(f^expected(q,m))[:10])
