def length(n,k):
 z=0
 while k:n,k=k,n%k;z+=1
 return z
def D(n,k):return length(n*n,k*k)-2*length(n,k)
def fam(m):
 return [i*e for i in range(1,m.bit_length())for e in (1,-1) if D(m*2,m+e*(1<<i))==0]
if __name__=='__main__':
 for a in (1,-1,3,-3,5,-5,7,-7,9,-9,11,-11,13,-13,15,-15):
  print(a,[fam((1<<j)+a)[:4] for j in [20,21,22,23,24,25,50,100]])
