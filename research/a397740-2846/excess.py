"""Run with OEIS b400000.txt as argument. Check full-height counts and the prefix identity."""
import sys
x = [int(s.split()[1]) for s in open(sys.argv[1]) if s.strip() and not s.startswith('#')]
R = F = S = left = largest = 0
right = []
for j, H in enumerate(x):
    m = k = -1
    count = 0
    for i in range(j-1, -1, -1):
        U = x[i]
        if k < 0 or (U-H)*(j-k) >= (x[k]-H)*(j-i):
            k = i
            count += 1
            R += U < H and m >= U
            F += U > H and m > H
        m = max(m,U)
        # Every unexamined roof has height at most largest and is farther.
        if (x[k]-H)*(j-i) > (largest-H)*(j-k):
            break
    assert count == H
    S += H
    left += H >= largest
    largest = max(H, largest)
    while right and H >= right[-1]:
        right.pop()
    right.append(H)
    assert S == 2*(j+1) + R + F - left - len(right)
print(len(x), S, R, F, left, len(right))
