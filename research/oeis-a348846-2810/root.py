from fractions import Fraction as F
from math import factorial as fac

def log_bounds(y):
    x = (y - 1)/(y + 1)
    assert 0 < x < 1
    low = 2 * sum(x**(2*i + 1)/(2*i + 1) for i in range(16))
    return low, low + 2*x**33/(33*(1 - x*x))

def integral(x, order):
    return sum((-1)**k * x**(k+2) *
               F(sum(fac(i)*fac(k-i) for i in range(k+1)),2*fac(k+2))
               for k in range(order+1))

for s in ('2.3528','2.3529'):
    u = F(s)
    low, high = log_bounds(u)
    a, b = log_bounds(2*u/(u+1))
    lo = 1-high+integral(u-2,17)-b/2
    hi = 1-low+integral(u-2,16)-a/2
    print(s, float(lo), float(hi))
    assert (lo > 0 if s=='2.3528' else hi < 0)
