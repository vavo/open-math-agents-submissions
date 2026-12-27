from chain import rows
def evaluate(n,span):
    R=rows(n)
    last=[[] for _ in range(n)]
    hits=set()
    pairs=set()
    for y in range(2,n):
        V=set(R[y][:-1])
        for u in V:
            p=len(R[u])
            j=y%p
            for a in range(p-2,max(j+1,j+p-span)-1,-1):
                if R[u][a] not in V:
                    continue
                x=y-(j+p-a)
                if x<1 or y-x>span:
                    continue
                pairs.add(u)
                if any(b<=x+1 and y-start<=span for start,b in reversed(last[u])):
                    hits.add(u)
                    assert p+2<=span
                last[u]=[(start,b) for start,b in last[u] if y-start<=span]+[(x,y)]
                break
    return len(pairs),len(hits)
for n in (511,513,2047,2049,8191,8193,25971,65535,65536,65537):
 print(n,*[evaluate(n,k) for k in (16,64,256)])
