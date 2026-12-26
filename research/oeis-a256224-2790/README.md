# A256224

[The OEIS entry](https://oeis.org/A256224) asks whether the sequence is a permutation of the positive integers. This directory contains necessary conditions for an omission. The general question remains open in this work.

Base.lean contains the recurrence, basic facts and the earlier omission lemmas. It builds on the work of @jh005479-sudo in upstream PR 162630 and @perturbedmuffin in PR 149298. Stream.lean gives a finite count at one prime. Aggregate.lean combines the demands of distinct primes without counting an earlier position twice. Compile in that order against Mathlib and Lean 4.33.1, producing an olean for each file. These are local lemma checks.

For an omitted m and a pair x,y of successive entries coprime to m, choose a prime p dividing x. Before the next entry z, every smaller integer b p^e with e positive, m dividing b and b dividing a power of m must already have occurred. At each such hit, the two preceding terms and the next term are coprime to m. The term two back is a multiple of p. Distinct p give disjoint demands because the only prime outside m is p.

Run Counts.py with the [OEIS b-file](https://oeis.org/A256224/b256224.txt) saved as bfile. The output gives the index of the actual hit, the first index where each necessary bound fails (zero if none), then final aggregate demand and capacity. The observed table is numerical evidence only. The inequality need not detect a hit even when one is present.

## Simultaneous bound

For every M ≥ 100 and prime p ≤ M, there is one positive integer W ≤ M^48 such that every omitted positive m ≤ M divisible by p shares some prime *other than p* with W. Entry.blockers proves this without assuming a bound on when p appears. Compile Birth, Gate, Window, Lift, Bound and Blocker after Stream. The outputs record the axioms for the main implications.

The first appearance of a prime q is at a product qr. Earlier terms are at most q². Among enough fresh primes q there is a birth whose previous two terms are both coprime to p, unless an earlier pair already gives the desired large output. For such a birth, the eligible smaller products r p t give many different earlier multiples of p by varying a small prime t. Their distinct two-step successors cannot all be small. This gives a consecutive pair x, y with p dividing x, both x and y at most M^24, and next value greater than M. Take W = xy.
## How many triples could be missed?

Fix a bound M ≥ 100 and a pool P of primes in [B,M] with B ≥ 1. Suppose B^(K+1) > M^48. Draw an arrow from p to each other prime of P dividing the integer W from Entry.blockers. There are at most K such arrows per vertex. For every missed m ≤ M supported on exactly three primes from P, every vertex of that triple has an arrow to another vertex of the triple. So the triple admits an ordering x, y, z with arrows from x to y and from y to z. There are at most |P| K² such paths.

In particular, if P consists of primes in [L,L²] and M=L^6, one can take K=288 for L≥3. This bounds the number of three-element supports with some omitted value at most M. As every squarefree triple product from P is at most M, at most 82944 |P| of those products can be missed. Prime exponents above the cutoff are outside the claim.

## Permanent blocking

Compile Sink.lean after Base.lean, then Uniform.lean. For every finite nonempty set S of primes, some p in S has the following property. For each other q in S, arbitrarily late consecutive pairs start with a multiple of p and avoid q at both positions. The positions can depend on q. Thus permanent blocking by a single other prime has no directed cycle. For a missed product with three distinct prime factors, at least one of those primes would need both alternatives as blockers at different times. Pairwise avoidance alone does not imply simultaneous avoidance.
