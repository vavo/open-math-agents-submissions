import sys,math
def probable(n):
 if n<2:return False
 d=n-1;s=0
 while not d%2:d//=2;s+=1
 for a in (2,3,5,7,11,13,17,19,23,29,31,37,41):
  if a>=n:break
  if n%a==0:return False
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
def intervals(path):
 vals={}
 for l in open(path):
  if not l.startswith('gap '):continue
  _,a,e,b,f,w=l.split()
  x,y=int(a)**int(e),int(b)**int(f)
  assert 0<y-x==int(w)
  vals[x,y]=(a,e,b,f)
 ends=sorted({k for pair in vals for k in pair})
 return [(x,y,*vals[x,y])for x,y in zip(ends,ends[1:]) if (x,y) in vals]
if __name__=='__main__':
 pairs=intervals(sys.argv[1]);print(len(pairs))
 for x,y,a,e,b,f in pairs:
  hits=[]
  for z in range(x,y+1):
   if probable(2*z*z-1):
    hits.append(z)
    if len(hits)==3:break
  if not hits or (len(hits)<3 and y>10**6) or (y-x<=70 and y>10**7):
   print('case',a,e,b,f,x,y,y-x,hits)
