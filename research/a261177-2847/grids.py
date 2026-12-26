from math import gcd
import re
from pathlib import Path
def grid(n):
    s=Path('oeis-a261177.R1.lean').read_text().split('theorem lower_'+str(n)+' ')[1]
    return [int(i)+1 for i in re.findall(r'\d+',s.split('#[')[1].split(']')[0])]
def score(n,g):
    assert sorted(g)==list(range(1,n*n+1))
    return sum(gcd(u,v)*((i//n-j//n)**2+(i%n-j%n)**2) for i,u in enumerate(g) for j,v in enumerate(g[:i]))
if __name__=='__main__':
    for n in range(6,14):print(n,score(n,grid(n)))
