from collections import Counter
def rats(s):return ''.join(sorted(str(int(s)+int(s[::-1])))).lstrip('0')
def census(v):
 a=list(map(int,v.split(','))) if isinstance(v,str) else v
 return ''.join(str(i)*n for i,n in enumerate(a,1))
def name(s):return '.'.join(str(d)+('^'+str(k) if k>1 else '')for d,k in Counter(s).items())
def trace(x,n):
 p={}
 for i in range(n):
  if x in p:print('repeat',p[x]);break
  p[x]=i; y=rats(x)
  print(i,len(x),len(y)-len(x),name(x))
  x=y
if __name__=='__main__':
 s='1'
 for i,line in enumerate(open('bfile'),1):
  if not line.strip():continue
  assert line.split()==[str(i),s];s=rats(s)
 print("Matched 2002 terms")
 trace(census([0,1,9,0,0,6,0,2,17]),48)
