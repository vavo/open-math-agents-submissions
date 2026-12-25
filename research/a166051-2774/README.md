# A166051 partial results

Lean 4.33.1, standard axioms. Third.lean excludes every k=69 mod 72 by an explicit witness at either floor(k/2) or floor(k/6)-1. No squarefreeness hypothesis. It reuses @vavo’s Dec 12 desk fold identity, following the merged R2 reduction. Wave.lean proves the sine profile supported on powers of two is nonnegative on [0,π]. That model prevents a classification by finite initial prefix tests and Toeplitz positivity alone.

For squarefree k=13 mod 24 put χ(n)=(n/k), a_n=χ(n)/n for n positive and a_0=0. If every prefix in the first half period is nonnegative, S(kθ/(2π)) sin θ is a nonnegative density on the circle by odd reflection of the prefix step function S. Its normalized cosine moments are m_0=1, m_n=(a_(n+1)-a_(n-1))/2 for n positive. Indeed integration by parts against the jumps gives sine coefficients proportional to a_n by the primitive Gauss sum identity. Thus (m_|i-j|) must be positive semidefinite. This argument is on paper.

In that residue class χ(2)=-1 and χ(3)=1. If every prime from 5 through 41 divides k, the 42 by 42 matrix is fixed. Running python3 locate.py produces the integer vector in witness with quadratic form -101/864 by rational arithmetic. This contradicts positivity. No such argument here excludes arbitrary prime patterns.

The broader numerical enumeration in moment.cpp was deliberately terminated (receipt1, exit 143). Its output is not used as evidence of any exclusion.

## The remaining multiples of three

For k = 3m, m = 6b+1 with b = 1 mod 4, put P(u) = sum of Jacobi symbols modulo m through u. Then all prefixes modulo k through (k−1)/2 are nonnegative if and only if
P(2b+t) ≥ max(P(4b+t), P(4b+t+1)) for 0 ≤ t ≤ 3b.
It follows that P(t) ≤ P(2b−t) ≤ P(2b+t) for 0 ≤ t ≤ b. See Blocks.lean and Compare.lean. In ordercheck.py, the additional shifted comparisons complete the criterion on the shorter range. The independent calculation checks 250 values of m below 6000. Only 7, 31, 55 pass. No proof of the uniform exclusion of larger m.

Strict.lean proves the shifted comparisons as well. If t<b and gcd(2b−t,m)=1, the adjacent partial sums P(2b−t) and P(2b−t−1) differ by one. Both lie between P(t) and P(2b+t), so S_k(6b−3t) is strictly positive. In particular when m is prime, no prefix at an index divisible by 3 strictly above 3b and at most 6b can vanish.

## Limits of the two dilation identities

The files cuts.log and primecuts.log give auxiliary sign functions at 357573 and 145501. Run python3 certify.py from here. It checks primality of the base, reconstructs both functions independently with Euler's criterion, and checks the sign, zero set, periodic reflection, both dilations, and every required prefix. It also locates an explicit failure of multiplicativity. These are counterexamples only to the sufficiency of the reduced constraints. The true Jacobi symbols give negative prefixes at both moduli.

RunPod orbits.cpp searched squarefree bases below 250000 of the indicated classes, restricting to 2 through 16 orbits. wide.cpp searched higher indices, exhaustively at m=6559 and by sampling at the other ten bases. Their negative results were superseded by local search using successive violated prefix inequalities (cuts.cpp and primecuts.cpp). See receipt2, receipt3 and verified.
