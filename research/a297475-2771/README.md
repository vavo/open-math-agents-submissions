# [OEIS A297475](https://oeis.org/A297475) and large prime factors

Torlach Rush, comments 1 and 2 on counts of totient preimages. Compile Peel then Return with the project Lean 4.33.1 and Mathlib. Run bound.cpp with g++ -std=c++17 -O3 -fopenmp. The census needs about 3 GB of RAM. The initial compatibility census phi.cpp is exploratory.

DONE: Both Rush conjectures for a recursively generated family, conditional on a small-base census. This is a written argument with the large prime split and numerical inequalities verified in Lean. Builds on thehalvo’s peeling idea and #220303.

Start with all positive t ≤ 250000000. Repeatedly adjoin Dq whenever D is in the family and q is prime > D+1. This family is closed under divisors by induction. Write u,v,c for min, max and size of a nonempty totient fiber at t. Propagate:
(i) If v=2u, the two conjectures hold and c=2 implies 12u+7 ≤ 21t.
(ii) If v<2u then 4 divides c and 9v > 35t.
Endpoint divisibility for c>1 is equivalent to v=2u: multiplying by a nontrivial integer preserves phi only for doubling an odd number.

At Dq all inverses are the disjoint union of (qd+1)S(D/d) for d dividing D with qd+1 prime. Indeed q must divide p−1 for some prime p dividing the inverse, since q² cannot divide the inverse. Then p≥q+1, p² also cannot divide the inverse, and multiplicativity gives the split. See Peel.peel, Peel.assemble, Peel.unique. Every d here is even and qd+1≥7. In particular 5-divisibility of endpoints is unchanged.

If v<2u, the same holds in every branch. Counts add, and scaling by qd+1 preserves the strict lower bound on 9v. If v=2u, u is odd and its double lies in the same branch. Only this branch attains ratio 2, since a second such branch would have the same endpoints. For t=D/d, put l=qd≥3t. If its size is 2 then 12u+7≤21lt by Peel.carry applied to this branch’s unscaled minimum. No other branch can fit since its scaled maximum exceeds 35lt/9>2u. If its size is greater than 2 the other counts add multiples of 4 and preserve both claims. No restriction on the number of successive large primes.

RunPod solphibound-1798201339: C++ segmented totient sieve through x=2000000000, retaining k≤250000000. This suffices since 15 distinct primes force phi above the cutoff and the product of p/(p−1) for the first 15 primes is <8. The 19566794 ratio-two fibers have no direct exception; at size two max u/t=19/12 (first at 116964), enough for (i) for t≥4. Below 4 only t=1 has size two. The four strict ratio fibers occur at 257 times 2^j for j=16..19, all size 8 and satisfying (ii). Finite computation not kernel certified. Thus look for a minimal counterexample to these strengthened invariants with no prime factor q>D+1 at k=Dq.
