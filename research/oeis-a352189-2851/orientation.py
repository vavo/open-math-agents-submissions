exec(open('certify.py').read().split('counts =')[0])
counts = Counter()
for p,q in zip(ps,ps[1:]):
    if p<11:
        continue
    if p not in idx:
        break
    for m in range(p+1,q):
        if m%6!=3:
            continue
        u = m-3
        N = idx[p]-1
        H = 2*u
        if u>=p:
            reason = 'u above p'
        elif gcd(a[N-2],u)!=1:
            reason = 'blocked at p'
        else:
            i = idx[H]
            assert i<N and a[i+1]!=2*p
            x = a[i-1]
            if x%2:
                reason = 'odd predecessor'
            elif gcd(x,m)>1:
                reason = 'shared predecessor'
            else:
                reason = 'clean'
        counts[reason]+=1
print(counts)
