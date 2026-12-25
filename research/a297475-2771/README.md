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

## Extension to arbitrary rough factors

Let D>0 and K>0, with every prime of K larger than D+1. No restriction on their number, exponents or relative sizes. If the two invariants hold for each t dividing D then they hold for DK. Compile Rough then Split after Return for the checked part. The argument combining counts is still on paper.

Factor each inverse uniquely as ny where n consists of all its prime powers above D+1. Since every prime in φ(y) is at most D+1, t=φ(y) divides D. Conversely every number with totient t has all primes at most D+1, so for each admissible n we get an entire branch n S(t) where φ(n)t=DK. See forward, backward, unique_parts. The factor n is odd and prime to 5: if 5 divides n then 4 divides DK, hence D≥4, impossible.

Every prime p of n exceeds 2D. Indeed p−1 divides DK and exceeds D so contains a prime of K as well as the factor 2. The key estimate 3t(n−φ(n))<n follows by induction on coprime factors. For a single prime power use 2t dividing D and p>2D. For n=ab with a,b>1 coprime, apply the estimate to each with 2t instead of t, possible because both totients are even and K odd. Add after multiplying respectively by b and φ(a), and use φ(a)≤a. See distortion and branch_bound. This gives precisely the slack to carry the primary size-two bound. The other count and endpoint arguments above apply verbatim with scaling n.

## A second divisor-closed initial domain

RunPod soloddcore-1798201613 (odd.cpp, g++ -std=c++17 -O3, receipt3). Tested all 20000000 targets m·2^r with m odd ≤999999, 0≤r≤39. Each prime p=1+d·2^c, d odd, c positive, is processed once. Update min, max and count of odd solutions in decreasing r using each possible prime power with totient d·2^c·p^(e−1). Decreasing order prevents reuse. For even solutions, take doubles of current odd and previous-level even solutions. No overflow of endpoints or counts since k<2^59 and x<8k (16 distinct primes would force φ(x)≥4434961926979584000 and the first 15 give ratio below 8). Primality uses the seven deterministic 64-bit Miller–Rabin bases. Found 963411 primary and 33276 secondary, no exception to either invariant. Like the first census this is computational evidence, not a Lean certificate.

Thus a minimal failure of the strengthened invariants would have to lie outside both initial domains and have no proper splitting DK as above, if the censuses are correct.
