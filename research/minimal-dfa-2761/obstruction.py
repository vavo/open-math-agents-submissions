"""Verify the seven-state stationary obstruction by finite checks."""
from stats import im, orbit
from profiles import reach

F = [[int(x) for x in f] for f in
     "0523456 3263402 3120406 4264342 5623436 0623416 3623451".split()]
Q = set(range(7))

def cut(C):
    return {tuple(sorted((i, j))) for i in C for j in Q-C}

s = 127
for j in "32453601602":
    s = im(F[int(j)], s)
assert s == 1
pairs = [{(1, 2), (2, 6)}, cut({2, 4}), {(3, 4)}, cut({4}),
         {(0, 4), (3, 4)}, {(0, 4), (3, 4), (4, 5)}, {(2, 6)}]
for j, P in enumerate(pairs):
    B = F[:j] + F[j+1:]
    assert all(tuple(sorted((f[i], f[k]))) in P for f in B for i, k in P)
    assert {sum(1 << i for i in p) for p in P} == set(orbit(B, 7))
    neighbors = [{i} for i in Q]
    for f in B:
        for i in Q:
            neighbors[i].add(f[i])
            neighbors[f[i]].add(i)
    C = {0}
    for _ in Q:
        C = set.union(*(neighbors[i] for i in C))
    assert (C != Q) == (j == 3)
assert all(len(reach(F, i)) == 7 for i in Q)
for i, f in enumerate(F):
    assert {x for x in Q if f[x] == 2} == ({1, 6} if i in (1, 3) else {2})
    assert {x for x in Q if f[x] == 4} == ({0, 3, 5} if i == 3 else {4})
print("Reset, 7 deletion graphs, connectivity and stationary preimages verified.")
