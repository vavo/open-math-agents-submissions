def build(q):
    m = 1 << (q-1)
    blocks = [(1 << (1 << j)) - 1 << ((1 << j)-1) for j in range(q.bit_length()-1)]
    masks = set()
    for v in range(q):
        allowed = m-1-sum(b for j,b in enumerate(blocks) if v>>j & 1)
        r = allowed
        while True:
            if not (r == allowed and 0 < v < q-1):
                masks.add(v*m+r)
            if not r: break
            r = (r-1) & allowed
    for x in masks:
        u=x
        while u:
            assert x^(u&-u) in masks
            u&=u-1
    assert {x for x in masks if (q*m-1)^x in masks} == {m-1,(q-1)*m}
    a=[(q-2)*m,m-1,(q-1)*m,q*m]
    old=masks-set(a[1:])
    for x,y in zip(a,a[1:]):
        assert y == next(r for r in range(q*m+1) if r not in old and not r&x)
        old.add(y)
    print('masks',q,len(masks),a)

def check(q):
    m=1<<(q-1)
    n=2*m-q+1
    def H(x):
        if x>=q*m:return 0
        if x==0:return n
        v=(x+m-1)//m
        return (1<<(q-v))-(q-v) if v<q else 0
    for d in range(-min(q-1,6),q.bit_length()):
        p=m<<d if d>=0 else m>>(-d)
        for t in range(q*m//p):
            l=2*p*(H((t+1)*p)+1)
            if t==0:r=n*n;l=2*p*n if p<m else l
            elif t*p<=(q-1)*m and p<m:l=4*p;r=2*n
            elif H(t*p):r=2*n*H(t*p)
            else:
                i=1<<(t.bit_length()-1)
                assert t>i
                r=2*H(i*p)*H((t-i)*p)
            assert l<=r,(q,d,t,l,r)
        if p>=n and 2*p<=q*m:
            v=p//m
            b=m>>v
            assert p*(H(2*p)+1)<=b*m
    print('bounds',q, q*m/n)
for q in (4,8,16):build(q)
for q in (4,8,16,32,64,128,256,512,1024):check(q)

def spare(q):
    m=1<<q
    z=m//2
    words=list(range(z))
    for v in range(1,q):
        bits=sum(((1<<(1<<j))-1)<<((1<<j)-1)
                 for j in range(q.bit_length()-1) if v>>j & 1)
        words.extend(v*m+r for r in range(z) if not r&bits)
    assert words.pop()==(q-1)*m
    words.extend(range(z,m-1))
    words.extend([(q-1)*m,m-1])
    assert len(words)==3*m//2-1
    when={x:i for i,x in enumerate(words)}
    for x in when:
        u=x
        while u:
            assert when[x^(u&-u)]<when[x]
            u&=u-1
    assert {x for x in when if (q*m-1)^x in when}==set(words[-2:])
    for j in range(q.bit_length()):
        L=m<<j
        c=sum(x<L and L-1-x in when for x in when)//2
        r=sum(x>=L and when.get(L-1-x%L,len(words))<i for i,x in enumerate(words))
        assert r==0 and c==1+sum(x>=L for x in when)
    assert not any(3*m+r not in when and m+r in when and 2*m+r in when for r in range(m))
    print('spare',q,'size',len(words),'unaccounted block 3',sum(x//m==3 for x in when))
for q in (8,16):spare(q)
