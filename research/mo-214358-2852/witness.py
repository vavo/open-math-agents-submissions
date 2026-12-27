from chain import rows
from math import lcm
D=25971
A=23520
r=rows(D)
periods=[len(r[x]) for x in range(A,D)]
print('size',D,'base',A,'adjacent',periods[:2],'shift',lcm(*periods))
print('r0',r[A])
print('r1',r[A+1])
assert periods[:2]==[132,36]
