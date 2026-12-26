from wall import actual,fold
for d in (16,32,64,128,256,512):
 b=actual(2*d)
 for i,j in [(3,2),(5,4)]:
  for x in range(d-i+j,2*d-j+1):
   assert b[fold(x,3*d-i-x)]<d
 for i,m,res,k in [(2,2,[1],1),(6,8,[3,5],3),(7,4,[2],2),(9,4,[2],2),(11,8,[4],4)]:
  for y in range(d-k+1):
   if y%m in res:assert b[2*d-i,y]<d
 assert b[2*d,3]==b[2*d-7,4]==3*d//2-1
 assert {p for p,t in b.items() if t==d}=={(2*d,d)}
 print(d,'OK')
