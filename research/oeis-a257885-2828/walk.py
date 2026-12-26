def walk(a,d,n):
 b=3*n+2*a+2
 v=1<<a
 z=1<<(b+d) if abs(d)<b else 0
 yield a,d
 for i in range(n):
  f=v|(z>>(b-a))|1
  x=(f^(f+1)).bit_length()-1
  v|=1<<x
  z|=1<<(b+x-a)
  a,d=x,x-a
  yield a,d
if __name__=='__main__':
 for a,d in [(0,2),(0,0),(1,0),(25,3),(11,13),(5,80)]:
  x,y=zip(*walk(a,d,1000))
  print((a,d),x[:21],y[1:19])
  print('n1000',min(set(range(1,2000))-set(x)),max(x),min(set(range(1,2000))-set(y)),min(set(range(1,2000))-set(-t for t in y)),max(y),min(y),sum(u*v>0 for u,v in zip(y[250:],y[251:])))
