a=119;A={119};D={232};m=1;p=0;q=0
for i in range(1,20000):
 while m in A:m+=1
 y=next(z for z in range(m,2*i+5) if z not in A and z-a not in D)
 h=y-a;A.add(y);D.add(h)
 if h>0:p+=1
 else:q+=1
 if h==-63:print(i+1,a,y,m);break
 a=y
