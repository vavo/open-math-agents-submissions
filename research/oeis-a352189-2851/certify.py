from math import gcd
from collections import Counter, defaultdict

a = [int(s.split()[1]) for s in open('b352187.txt') if s.strip() and not s.startswith('#')]
idx = {x:i for i,x in enumerate(a)}
assert len(idx) == len(a)

def factors(x):
    p = 2
    while p*p <= x:
        if x%p == 0:
            yield p
            while x%p == 0:
                x //= p
        p += 1
    if x > 1:
        yield x

fs = {x:list(factors(x)) for x in range(1,max(a)+2)}
ps = [x for x in fs if fs[x] == [x]]
edges = defaultdict(list)
for i in range(len(a)-2):
    z,x,y = a[i:i+3]
    for r in fs[x]:
        edges[r].append((i,z,y))

def certificate(m,r,N):
    k = m//r
    choices = []
    for i,z,y in edges[r]:
        if i+2 > N:
            break
        if y > m:
            if gcd(y,z) != 1:
                return 'fallback', [i]
            if z%r:
                choices.append((max(fs[k][0],fs[z][0]),z,i))
    bound = used = 1
    selected = []
    for b,z,i in sorted(choices,reverse=True):
        if gcd(used,z) != 1:
            continue
        used *= z
        bound *= b
        selected.append(i)
        if bound > k:
            return 'product', selected

counts = Counter()
for p,q in zip(ps,ps[1:]):
    if p < 3:
        continue
    if p not in idx:
        break
    N = idx[p]-1
    assert a[N] == p*2
    for m in range(p+1,q):
        for r in fs[m]:
            c = certificate(m,r,N)
            if c:
                break
        assert c and idx[m] < N, (p,m)
        kind, L = c
        counts[kind,len(L)] += 1
        if m in (77,121):
            print(m,r,kind,[a[i:i+3] for i in L])
print('Terms',len(a),'last composite',m,'cases',sum(counts.values()),counts)
