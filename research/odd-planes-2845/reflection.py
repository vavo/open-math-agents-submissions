"""Check the combinatorial hypotheses of split.note for the three largest integer bases."""
import json
from itertools import combinations
from math import gcd
from collections import defaultdict

def check(P):
    n=len(P)
    core=set(range(n))-{5,8}
    b={i:P.index([-x,-y]) for i,(x,y) in enumerate(P) if i in core}
    assert set(b.values())==core
    directions=defaultdict(list)
    for i,j in combinations(range(n),2):
        x,y=[a-b0 for a,b0 in zip(P[j],P[i])]
        d=gcd(x,y)*(1 if y>0 or y==0 and x>0 else -1)
        directions[x//d,y//d].append((i,j) if d>0 else (j,i))
    links=set()
    for E in directions.values():
        if len(E)!=2:continue
        (i,j),(k,l)=E
        if j in core and i in core and b[j]==k and b[i]==l:
            links.update([tuple(sorted((i,k))),tuple(sorted((j,l)))])
    edges=[(0,i) for i in [11,9,7,4,3,2]]+[(13,i) for i in [2,4,6,9,10,11]]+[(1,10),(12,3)]
    if n==16:edges.extend([(1,14),(1,15)])
    if n==18:edges.extend([(2,14),(11,15),(11,16),(2,17)])
    assert all(tuple(sorted(e)) in links for e in edges)
    seen={0}
    for _ in range(n):
        for i,j in edges:
            if i in seen or j in seen:seen.update([i,j])
    assert seen==core
    for s,extra in [(1,5),(-1,8)]:
        diag={i for i,(x,y) in enumerate(P) if y==s*x}
        assert P[extra]==[-1,-s] and extra in diag
        assert sorted(P[i][0] for i in diag-{extra}) in ([-5,5],[-5,-3,3,5])
        E={(i,j) for i,j in directions[s,1] if i not in diag}
        assert len({x for ij in E for x in ij})==2*len(E)
        assert E=={(b[j],b[i]) for i,j in E}
        print(n,s,sorted(E))
for P in json.load(open('grids'))[3:]:check(P)
