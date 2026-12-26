from collections import Counter
from itertools import combinations_with_replacement as combos
from math import gcd
def rotor(x):
 return tuple(sorted((a+b-1)%9+1 for a,b in zip(x,x[::-1])))
def families(n):
 seen=set()
 for x in combos(range(1,10),n):
  if x in seen or gcd(*Counter(x).values())>1:continue
  p=[];q=x
  while q not in seen:
   p.append(q);seen.add(q);q=rotor(q)
  if q in p:
   cycle=p[p.index(q):]
   if gcd(*Counter(q).values())==1:yield cycle
if __name__=='__main__':
 for n in range(1,16,2):
  c=list(families(n));print(n,len(c),Counter((len(t),max(len(set(a)) for a in t)) for t in c).most_common(12))
  if n==3:print(c[:4])
