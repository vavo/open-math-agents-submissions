from bisect import bisect_right
exec(open('certify.py').read().split('counts =')[0])

def sufficient(pidx,m,r,primeonly):
    top = idx[ps[pidx]]-1
    count = 0
    for i,z,y in reversed(edges[r]):
        if i+2>=top or gcd(z,m)>1 or (r*z)%a[i+1]:
            continue
        if primeonly and fs[z]!=[z]:
            continue
        count += 1
        j = bisect_right(times,i)-1
        if j<0:
            break
        b = ps[j+1]-1
        if count > (m-1)//r-b//r:
            return True
        if j < pidx-120:
            break
    return False

times = [idx[p] for p in ps if p in idx]
for pure in (True,False):
    c=Counter()
    for j in range(4,len(times)):
        p,q=ps[j:j+2]
        for m in range(p+1,q):
            ok = any(sufficient(j,m,r,pure) for r in fs[m])
            c[min(fs[m][0],5),ok]+=1
    print(pure,c)
