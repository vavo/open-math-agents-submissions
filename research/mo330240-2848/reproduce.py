from alg import *
for m in (32, 52, 64, 128, 256):
 print(m, 'C', piv(C[:m])[0], 'B', piv(B[:m//2])[0])
assert piv(C[:52])[0] == 14 and piv(B[:26])[0] == 13
assert H == add(A,prod(X,C))
assert T == add(R,prod(X,S,R))
assert prod(add(R,S),X) == prod(W,S)
