"""Shorten the Bierbrauer-Edel generator listed at
https://www.codetables.de/BKLC/BKLC.php?q=3&n=23&k=8 on its last two coordinates.
"""
from itertools import product
from collections import Counter
rows = [
    '1000000000020011101202012',
    '0100000000120211112002120',
    '0010000000221120112112110',
    '0001000000111112100001100',
    '0000100000010202021210021',
    '0000010000021121100210001',
    '0000001000011210120210112',
    '0000000100120000112221222',
    '0000000010211211002010210',
    '0000000001022212000201121',
]
g=[list(map(int,row)) for row in rows]
for r,c in enumerate([23,24]):
 i=next(i for i in range(r,len(g)) if g[i][c])
 g[i],g[r]=g[r],g[i]
 g[r]=[x*g[r][c]%3 for x in g[r]]
 for j in range(len(g)):
  if r!=j:
   g[j]=[(x-g[j][c]*y)%3 for x,y in zip(g[j],g[r])]
basis=g[2:]
assert all(x[-2:]==[0,0] for x in basis)
cols=list(zip(*basis))[:23]
hist=Counter(sum(sum(a*b for a,b in zip(m,c))%3!=0 for c in cols)
             for m in product(range(3),repeat=8))
assert hist[0]==1 and min(set(hist)-{0})==10
print('Shortened generator')
for row in basis:print(''.join(map(str,row[:23])))
print('Weight distribution',sorted(hist.items()))
