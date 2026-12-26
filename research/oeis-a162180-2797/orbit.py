from math import isqrt
def neigh(m,d,up):
 r=m//d
 if d<r and up:
  return next((i for i in range(d+1,isqrt(m)+1) if m%i==0),r)
 if up:return m//next(i for i in range(r-1,0,-1) if m%i==0)
 if d>r:return m//next((i for i in range(r+1,isqrt(m)+1) if m%i==0),d)
 return next(i for i in range(d-1,0,-1) if m%i==0)
def walk(n):
 m=d=1
 for i in range(n):
  h=neigh(m+d,d,True)
  yield m,d,m//d,h,(m+d)//h
  m+=d+h
  d=neigh(m,h,False)
if __name__=='__main__':
 import sys
 a=list(walk(int(sys.argv[1])))
 for i,line in enumerate(open('bfile').read().splitlines()[1:]):assert int(line.split()[1])==a[i//2][1+i%2*2]
 print('last',a[-1], 'first lows above sqrt',[(i,t) for i,t in enumerate(a) if t[1]>t[2]][:8])
 print('max',max(a,key=lambda t:t[1]),max(a,key=lambda t:t[1]/t[2]))
 b=[i for i,t in enumerate(a) if t[1]==1]
 print(len(b),b[-5:]);print(sorted([(j-i,i,a[i][0],max(d for _,d,*_ in a[i:j])) for i,j in zip(b,b[1:])],reverse=True)[:5])
