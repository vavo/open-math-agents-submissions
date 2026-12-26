# A necessary witness size for MO 501564

Written argument, separate from the Lean lemmas in this directory. Let F in ℤ[x,y,n] have no integer zeros at negative n. For every fixed 0 < α < 19/35, there is a fixed arithmetic progression of positive density such that among its members up to N, all but o(N) have **no** solution with |x|, |y| ≤ N^α. In fact the progression below does not depend on α.

Set R = N^α and H = N^(3/35). Remove from F every factor n−P(x,y) over ℚ with P of degree at most four in each variable. Work first with the remaining polynomial G of total degree d. A constant needs no further treatment. No integral pair (x,y) makes G identically zero as a polynomial in n, since this would give a negative input. Count integral triples in the box |x|,|y| ≤ R and 0 ≤ n ≤ N.

## One row

Fix an integral y. Apart from O_d(1) exceptional x, the real curve G(x,y,n)=0 in this box is the union of O_d(1) smooth graphs n=f(x), each on an interval. Moreover one can cut the graphs into O_d(1) intervals on each of which |f⁽⁵⁾| is everywhere less than H⁻¹⁵ or everywhere at least H⁻¹⁵.

Indeed, drop repetitions and vertical factors from the specialized polynomial. Cut at vertical factors, zeros of the leading coefficient and discriminant in n, and intersections with the boundaries n=0,N, retaining constant boundary graphs separately. The ordered simple real roots continue on each remaining interval. Implicit differentiation five times gives a rational expression with degrees bounded in terms of d and denominator a power of the n derivative. Intersect with the two threshold equations after clearing this denominator. On an irreducible component each equation holds identically or gives O_d(1) intersection points by elimination. The cut positions cost O_d(1) integral triples in this row, since each integral pair has at most d possible n.

On a large-derivative interval of length L use six equally spaced points in its interior spanning nearly L. The fifth forward difference has absolute value at most 32N and at least H⁻¹⁵ times the fifth power of the spacing, by the repeated mean value theorem. Thus L = O(N^(1/5) H³).

On a small-derivative interval, split into pieces of length at most H. For any six integral points on a piece, the integer determinant with columns 1,x,x²,x³,x⁴,n equals the Vandermonde times the fifth divided difference. Its absolute value is at most H¹⁵ H⁻¹⁵ / 5! < 1. Thus all such points on the piece lie on one rational polynomial graph of degree ≤4 by interpolation at five points, or there are fewer than five. If this graph contains more than 4d points, substitution forces it to divide the specialized polynomial.

Consequently, outside a total of

    O_d(R (1 + N^(1/5) H³ + R/H)) = o(N)

triples, every triple lies on one of at most d rational quartic-or-lower polynomial graphs in its row. Repeat in columns. Both error exponents α+16/35 and 2α−3/35 are strictly below 1.

## Combining rows and columns

Make one vertex for each distinct such graph in each row and column. For each remaining triple choose a representing row graph and column graph and draw their edge. This is a simple bipartite graph with O_d(R) vertices on either side.

Five distinct column vertices cannot have 4d+1 common row neighbors. In that case there would be at least five distinct rows, so the column x values must be distinct too. Otherwise two different polynomials of degree ≤4 at the same column agree at five y values. Now all common row neighbors must also have distinct y values. Interpolate the five column polynomials in x to form P(x,y) over ℚ with each degree ≤4. At each common row it coincides identically with that row polynomial by five-point interpolation. Thus G(x,y,P(x,y)) vanishes identically in x at more than 4d values of y. Its degree in y is at most 4d, forcing the forbidden global factor.

Counting five-element subsets of column neighbors gives a sum of binomial coefficients bounded by 4d times the number of column five-subsets. For row degrees at least five, the fifth powers are bounded by a constant times those binomial coefficients. Hölder gives O_d(R + R^(9/5)) edges, again o(N) since 19/35 < 5/9.

## Removed polynomial factors

If P has total degree e≥3, choose a primitive integral direction where its leading form is nonzero and complete to a unimodular basis. There are O_P(R) lines parallel to this direction meeting the box on integer lattice points. On each, P has fixed nonzero leading coefficient, so |P|≤N requires the variable to be within O_P(N^(1/e)) of one of its complex roots. The total O_P(R (1 + N^(1/3))) is o(N).

For smaller degrees ignore factors never attaining an integer. If one value is integral, P is integral throughout the associated residue class modulo a common denominator. Thus the quadratic part is positive semidefinite and the linear part vanishes on its kernel. Otherwise a rational direction in that class gives arbitrarily negative integral values. Ranks zero and one give O_P(1 + √N) distinct values by completing the square along a rational linear form.

For each positive definite quadratic write P = c + q(x−a,y−b) with rational center and positive definite rational binary form q. Choose a fresh odd prime p avoiding denominators with minus the determinant of q a quadratic nonresidue. Such primes exist outside every finite list. For the negative squarefree representative D of this square class take a positive odd M congruent to −1 modulo 8|D| times the excluded primes. By Jacobi reciprocity (D/M)=−1, so some prime divisor works. Then q is anisotropic modulo p. If n−c has valuation exactly one at p, reduction forces both centered coordinates divisible by p locally, giving valuation at least two, impossible. Prescribe n ≡ c+p modulo p², using the modular inverse of the denominator of c. Combine the finitely many prescriptions by CRT. If there are none take all integers.

This proves the assertion. It does not bound the smallest witness from above or decide whether a defining F exists. In particular it allows exponential heights.
