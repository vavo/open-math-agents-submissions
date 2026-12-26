from walk import walk
for a,d in [(0,100),(0,2),(1,0)]:
 P=Q=p=q=0;last=-1;best=-1;Y=set()
 for i,(x,y) in enumerate(walk(a,d,131072)):
  Y.add(y)
  if y>0:P+=1;p+=y-P
  if y<0:Q+=1;q+=-y-Q
  if P-Q==2:last=i;best=max(best,min(P-p,Q-q))
  if i in [32768,131072]:
   print(a,d,i,last,best,min(k for k in range(1,i) if -k not in Y),min(k for k in range(1,i) if k not in Y))
