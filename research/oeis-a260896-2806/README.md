# A260896 • No bounded-gap cover for the critical indices

The two notes give a written argument excluding every bounded set of values of |k²−2h²| as a solution to all the remaining critical Pell indices. The second note makes the obstruction effective. Neither note excludes witnesses of unbounded gap. The original conjecture remains open.

Lean 4.33.1 checked the integral part of the second argument locally. It uses the standard axioms and no Mathlib imports.

    lean Barrier.lean

The input hypotheses in PellBarrier.small are an upper bound on half the trace, a lower bound coming from a nonzero multiple and a distance to a multiple of 2g². The proof reduces the unrestricted inputs to a finite box and checks it with the kernel. The Pell-unit identities and real inequalities used to obtain these hypotheses remain on paper. No official checker result.

## Three-term construction

The paper lemma in rational.note treats a variable-gap family at t=6r+3. The coefficient ratio w must be rational. For the remaining case write b=(a+d√2)/c and L=λ³. Substituting δ=bb' gives 6δw²+(3−10δ)w+3δ−2=0. The pod search quartic.cpp checks the square discriminant and screens the limiting error in floating point. Its output in receiptQ is a shortlist, without any claim of exhaustive exclusion.

The next error coefficient is H=(3−2w)/δ²−(7−30w+30w²−4w³). A necessary bound is L|b|⁶|H|/2+|wδ⁴|/(L|b|⁶) ≤ 2√2. The two summands arise from the error at the midpoint and the conjugate of W respectively.

For r running over multiples of all coefficient periods, W(1) and m(1) must be integral. Since R² is rational, R is a rational multiple of 1 or √2. For each case write R=qD with D fixed. The coefficients of W(1) are those of Lb²(1+b+wb²)/D divided by q, so q must divide their rational gcd G if G is nonzero. Then m(1) evaluated at q=G must be integral since it scales quadratically. The rational script retains zero gcd as inconclusive and tests both signs for each shortlist entry.

    python3 sieve.py receiptQ

There were no surviving entries. The earlier search of quadratic-irrational ratios in quarticw.cpp and receiptW is superseded by the argument at 3. No Lean check for this part.
