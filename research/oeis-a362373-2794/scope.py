from collections import Counter
a=[0];d={0:0};k=0;miss=[];g=[0];stats=Counter()
for n in range(1,16385):
 b=a[-1]
 if n in d:y=d[n];c='i'
 elif b>=n and b-n not in d:y=b-n;c='s'
 else:y=b+n;c='p'
 stats[c]+=1
 if k==y and k>0:miss.append((k,n,c))
 a.append(y)
 d[y]=d.get(y,0)+n
 while k in d:k+=1
 g.append(k)
for l in open('b362373'):
 if l.strip() and l[0].isdigit():
  i,t=map(int,l.split());assert a[i]==t
print(stats,g[-1],a[:13],len(miss),miss[-8:])
print([i for i in range(1500) if i not in d][:30],Counter(c for _,_,c in miss))
