from collections import Counter
def step(a):
 b=[]
 for i in range(len(a)):
  c=Counter()
  for k,j in enumerate([1,2,0,2,1]):
   if not j or k>i:continue
   for y in a[i-k]:c.update([y+j,y-j])
  b.append({y for y,n in c.items() if n==1})
 return b
if __name__=='__main__':
 for start in [{0},{0,8},{-8,0,8}]:
  a=[start,set(),set(),set()]
  for i in range(5):
   print(i,*map(sorted,a))
   a=step(a)
