from chain import rows

def measure(n,d):
    R = rows(n)
    exact = count = 0
    for x in range(1,n):
        row = R[x]
        if any(y % d == 0 for y in row[:-1]):
            continue
        exact += 1
        p = len(row)
        count += sum(1+(n-j)//p for j,y in enumerate(row,1) if y>n-d)
    return exact, count

for m in [3,17,127,1023]:
    for d in [1,2,4,8,16,32,64,128,256]:
        n = m*d
        exact,c = measure(n,d)
        print(m,d,n,exact,c,'%.6f'%(c/n**2))
