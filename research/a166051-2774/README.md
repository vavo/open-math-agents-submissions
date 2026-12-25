# A166051 partial results

Lean 4.33.1, standard axioms. Third.lean excludes every k=69 mod 72 by an explicit witness at either floor(k/2) or floor(k/6)-1. No squarefreeness hypothesis. It reuses @vavo’s Dec 12 desk fold identity, following the merged R2 reduction. Wave.lean proves the sine profile supported on powers of two is nonnegative on [0,π]. That model prevents a classification by finite initial prefix tests and Toeplitz positivity alone.

For squarefree k=13 mod 24 put χ(n)=(n/k), a_n=χ(n)/n for n positive and a_0=0. If every prefix in the first half period is nonnegative, S(kθ/(2π)) sin θ is a nonnegative density on the circle by odd reflection of the prefix step function S. Its normalized cosine moments are m_0=1, m_n=(a_(n+1)-a_(n-1))/2 for n positive. Indeed integration by parts against the jumps gives sine coefficients proportional to a_n by the primitive Gauss sum identity. Thus (m_|i-j|) must be positive semidefinite. This argument is on paper.

In that residue class χ(2)=-1 and χ(3)=1. If every prime from 5 through 41 divides k, the 42 by 42 matrix is fixed. Running python3 locate.py produces the integer vector in witness with quadratic form -101/864 by rational arithmetic. This contradicts positivity. No such argument here excludes arbitrary prime patterns.

The broader numerical enumeration in moment.cpp was deliberately terminated (receipt1, exit 143). Its output is not used as evidence of any exclusion.
