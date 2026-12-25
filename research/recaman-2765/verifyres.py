from itertools import accumulate
s='++---+'*7+'-+++'+('-------+++++++'+'-+'*7)*3
u=[0]+list(accumulate(1 if v=='+' else -1 for v in s))
W=sum(any(u[t]==u[r]+1 and sum(u[i]-u[r] for i in range(r,t))==-1 for r in range(t)) for t in range(len(s)) if u[t+1]>u[t])
D=s.count('-')
d=sum(u[t]==u[-1] and c=='-' for t,c in enumerate(s))
assert (len(s),W,D,d)==(130,34,64,31)
print(s,W,D,d)
