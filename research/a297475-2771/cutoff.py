"""Exact support bound when neither 9 nor 25 divides the totient."""
from math import isqrt, prod
ps = [p for p in range(7,3918,2) if p%3 == 2 and p%5 != 1
      and all(p%d for d in range(2,isqrt(p)+1))]
assert len(ps) == 203
def below(n):
    return 128*77*prod(ps[:n]) < 255*60*prod(p-1 for p in ps[:n])
assert below(202) and not below(203)
print(ps[201],ps[202])
