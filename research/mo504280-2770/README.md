# Digit-disjoint factors in base seven

[MO 504280](https://mathoverflow.net/questions/504280), Jack Edward Tisdell. Cute.lean uses the IsCute definition of @vubui from upstream statements/mo-504280.lean. Build Cute, Lift, Any in that order in Lean 4.33.1 with the project Mathlib. The theorem is Cute.arbitrary in Any.lean.

DONE: Base 7 has arbitrarily large cute numbers in EVERY residue class modulo EVERY positive integer, with the same two digit alphabets X={0,1,5,6}, Y={2,3,4}. Kernel checked in Lean 4.33.1. Thus no obstruction using only a single fixed congruence class (or finite list, by taking the product) can work here.

Each nonzero residue mod 7 has a pair x in X, y in Y with xy equal to it, for which yX+xY covers all residues. Extend both factors one digit at a time, since changing the next digits by a,b changes the next product digit by ay+bx mod 7. If a target is divisible by 7, shift x by one position and extend y at the high end. This proves coverage modulo 7^k. For any m coprime to 7 and c,c+1 in one alphabet, z ↦ c+7z permutes residues. Take a positive number of steps returning to the current residue, replacing c by c+1 in the last step. This increments the residue and strictly increases the integer. So each high part independently hits arbitrary residues mod m with arbitrarily large values. Choose the factors 1 and n mod m, preserving the prescribed low blocks, to finish modulo 7^k m.

This controls residues of the products individually. It does not make their integer differences one.

DONE: Joint high and low approximation in base 7, with BOTH factors large. Kernel checked Cute.both in Lean 4.33.1. For k,m≥0 put P=7^k and Q=7^m. Whenever
  3504(PQ)^2 ≤ 3n ≤ 3626(PQ)^2,
EVERY residue r mod Q has a base-seven cute representative w with
  |w−n| ≤ 74 P Q².
In particular any number of prescribed low digits can coexist with arbitrary relative accuracy in that interval. This differs from requiring a large base.

Use X={0,1,5,6}, Y={2,3,4} as in #3135741. Start the two high prefixes at (48,24)=(66,33) in base 7. Restrict the ratio by 19(y+1)≤10x and 10(x+1)≤21y. At each step (x,y) ↦ (7x+i,7y+j) preserves this and the twelve new intervals [x(3y+1),(x+1)(3y+2)] cover 49 times the old one. Use the children for i=0,1 alternating with j=2,2,3,3,4,4 then i=5,6 with the same j. All successive intervals overlap. After k steps append two m-digit blocks chosen by the lifting lemma for r. Both the target and actual product now lie in [xy Q²,(x+1)(y+1) Q²]. Width ≤ 74 P Q². What remains is exact control of the middle digits. The absolute error in units of Q grows, so this does not give consecutive products.

DONE: Exact base-12 triples with all six factors growing, using the same two disjoint digit sets throughout. Lean Cute.triple and Cute.three verified. Write T=12^(k+2) for arbitrary k≥0 and N=1685040 T²+5662 T−26. Then
N   = (168T+1)(10030T−26)
N+1 = (170T+1)(9912T−25)
N+2 = (2065T+12)(816T−2).
Each left factor uses only digits ≤4. Each right factor uses only digits ≥5. Each exceeds T. All coefficients written in decimal. These were obtained by searching three squares in arithmetic progression.

The limitation is exact. Suppose four successive translates P T²+Q T+R+i, i=0..3, P≠0, factor as (a_i T+b_i)(c_i T+d_i) with fixed integer coefficients at three distinct T. Lean Cute.shift gives (a_i d_i−b_i c_i)²=Q²−4PR−4Pi. These four integer squares would be a nonconstant arithmetic progression, impossible by Fermat (external theorem, https://arxiv.org/abs/0712.3850). Thus a fixed affine shift in both factors cannot produce longer runs, even if the digit restrictions are removed. More general families and the root remain open.

DONE: Even several independent block lengths cannot extend the affine family in #3136013 to four consecutive numbers if all factors vary and are multiaffine. New Lean lemma Cute.independent is more general than polynomials: for arbitrary nonempty parameter sets A,B,C,D and integer-valued functions,
  F(a,b) G(c,d) + 1 = H(a,c) K(b,d)
on the entire Cartesian product forces at least one of the four functions to be constant. The four groups of parameters are the intersections of the two ways of assigning each parameter to one of the factors. Empty groups correspond to singletons.

Proof: suppose F varies in a at some fixed b. At any c take a two-by-two rectangle of such a's and two d's. The right side has determinant zero, so G is independent of d. If nonconstant it must vary in c. Using a rectangle in b and c now forces F independent of b. Then the left is independent of b,d so K must be constant unless H is identically zero. Other orientation by symmetry.

Application on paper: four consecutive products, each splitting into two nonconstant integer polynomials of degree ≤1 separately in each of arbitrarily many parameters, on a grid with at least three choices per coordinate. The identities hold polynomially by interpolation. If a variable occurs in both factors of one product, specialize other variables at integer values preserving both nonzero slopes. This is possible since their product is a nonzero polynomial. Apply #3136013 and Fermat. Otherwise in each product the two factors depend on disjoint parameter sets and Cute.independent applies to the first two products. This leaves coupled scales, higher degrees or factors fixed across the family.

DONE: Lean Cute.rootBound. For any integer polynomial P of arbitrary degree and any parameter T, a construction of length L using a monic linear factor of each translate P(t)+i in the digit-disjoint factorization at t=T satisfies L < 2 b^b. No common bound on the degree or the coefficients is needed.

If x_i is that factor at T, then P(T−x_i)=−i. Hence x_i−x_j divides i−j. The x_i are distinct and their diameter is at most L−1, so they fill a consecutive interval of L integers. Every 2 b^b consecutive nonnegative integers contain an integer whose base b expansion contains every digit, by prescribing a suffix with all digits and a nonzero leading part. It cannot be disjoint from the digits of a second factor >1. Thus interpolation constructions like P(t)=t+∏(t+i) cannot work. This says nothing against factorizations at a single value T that do not arise from monic linear factors of the polynomial translates.

DONE: More general obstruction for #3136139, arbitrary degree and varying linear factors. Suppose each P(t)+i has integer linear factor a_i t + b_i, with pairwise coprime slopes, and at a fixed integer T all these factors are >1 and have digit-disjoint cofactors >1. Then length is bounded in terms of the base. Lean Cute.slopeDet, start, extend verify the determinant and local rigidity steps below. Propagation and final counting on paper.

Write v_i=(a_i,b_i). For u a_i+v a_j=1, at t=−u b_i−v b_j both factors are multiples of det(v_i,v_j). Hence det(v_i,v_j) divides j−i. At most one slope is even, so take the longer contiguous all-odd part. Consecutive determinants have absolute value 1. At distance two they are even by parity and hence have absolute value 2. By independently changing signs of the first three vectors put them in arithmetic progression x,y,z with z=2y−x (Cute.start). For the next vector t,
  det(x,t) = 2 det(y,t) − det(z,t).
The terms on the right have magnitudes 4 and 1. The result divides 3, so det(y,t)=2 det(z,t), and t=±(2z−y). Keep the sign that extends the progression. Sign changes preserve oddness and divisibility, so induction continues.

At T the selected factors are absolute values of a single affine function of the index. On a subinterval of at least half this length they form an arithmetic progression. It cannot be constant since a common factor >1 cannot divide consecutive terms. Reverse if necessary. For step d>0 write d=b^e u with b not dividing u. Ignoring e fixed suffix digits leaves step u. For K=b², gcd(u,b^K)≤b^K/2^K (some prime of b occurs to strictly lower valuation in u). Over b^K terms the residues mod b^K thus hit the interval prescribing the top b digits to be 1,2,…,b−1,0, since its length b^(K−b) is at least this gcd. This contradicts digit-disjointness. For b=2 the obstruction is immediate.

Even over long varying-coefficient families, a successful linear-factor construction must therefore evade the coprime slope hypothesis or have exceptions.

DONE: The shared-slope case has a sharp obstruction for positive roots. Lean Cute.commonStrict. If P(t)=(at−u)Q(t) and P(t)+1=(at−v)R(t) hold on the positive rationals, a>0 and u,v natural with u>0, the second cofactor cannot stay strictly above 1. At t=u/a the equation reads 1=(u−v)R(t). With R(t)≥1 this already forces u−v=1. Cute.commonSlope gives length <2 b^b for nonnegative roots and cofactors ≥1, via consecutive factors at the evaluation point.

In particular, if R is an integer polynomial with R(0)>0 and R(b^k)>1 having digits disjoint from a b^k−v for arbitrarily large k (a,v positive integers), then R has no negative coefficient. Otherwise take the highest negative coefficient. At all large k its base-b^k block, including a possible borrow of 1 from below, lies just below b^k, so contains b−1, also in a b^k−v. Thus R(t)>1 for t>0. The block observation is on paper. This rules out even two such offsets with a common positive slope and negative constant terms. It does not cover linear factors with positive constant terms, or factorizations without a uniform polynomial identity.
