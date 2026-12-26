from seeds import *
from collections import Counter
def blocks(S):
 return tuple(frozenset((x,y) for x,y in S if x%2+2*(y%2)==i) for i in range(4))
def graph(A,D):
 E={p:set() for p in all4[1]}
 for x,y in A:
  for u,v in D:
   if abs(x-u)==abs(y-v):E[u,y].add((x,v))
 return E
def matching(E):
 m={}
 def add(p,seen):
  for q in E[p]-seen:
   seen.add(q)
   if q not in m or add(m[q],seen):
    m[q]=p;return True
  return False
 for p in E:add(p,set())
 return len(m)
all4=blocks({(x,y) for x in range(14)for y in range(14)})
if __name__=='__main__':
 M=set();freq=Counter()
 for s in open('C5'):
  A,B,C,D=blocks(decode(s))
  freq[tuple(sorted((tuple(sorted([len(A),len(D)])),tuple(sorted([len(B),len(C)])))))] +=1
  M.add((A,D));M.add((frozenset((13-x,y)for x,y in B),frozenset((13-x,y)for x,y in C)))
 print(len(M),freq.most_common(10))
 print(Counter((len(A)+len(D),matching(graph(A,D)))for A,D in M))
