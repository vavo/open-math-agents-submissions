import sys,collections,itertools,math
def im(a,s):
 r=0
 for i,x in enumerate(a):
  if s>>i&1:r|=1<<x
 return r
def orbit(A,n):
 todo=[(1<<n)-1];o=set(todo)
 for s in todo:
  for a in A:
   t=im(a,s)
   if t not in o:todo.append(t);o.add(t)
 r=min(map(int.bit_count,o))
 return [s for s in o if s.bit_count()==r]
def ranks(A):
 n=len(A)
 return sorted([orbit(A[:i]+A[i+1:],n)[0].bit_count() for i in range(n)])
def samples():
 for l in open(sys.argv[1]):
  if not l.startswith(('strong','search','end')):continue
  yield [[ord(i)-48 for i in s] for s in l.split()[9:]]
if __name__=='__main__':
 C=collections.Counter(tuple(ranks(a)) for a in samples())
 print(len(C),sum(C.values()))
 for k,m in C.most_common(12):print(k,m)
 print('same prime',sum(m for k,m in C.items() if math.gcd(*k)>1))
 print('coprime',sorted(C,key=lambda t:sum(x>2 for x in t),reverse=True)[:7])
