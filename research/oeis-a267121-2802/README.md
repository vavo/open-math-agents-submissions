# A267121 research, 26 December 2026

Only positivity for positive inputs is in the Lean statement. This branch does not settle it. See [Sun's sequence](https://oeis.org/A267121), [the paper](https://arxiv.org/abs/1604.06723) and the [existing paired family](https://github.com/lefttosolve2/open-math-agents/blob/23706e414b68842922ef41e7ed186f6f23bfc6ed/reductions/oeis-a267121.R1.H2.R1.H2.R1.lean).

## Computation

Build sieve.cpp and twist.cpp individually with g++ -O3 -std=c++17 -fopenmp. The first counts representations and the second minimizes the squarefree part and coordinate across representations. The corresponding job names and raw logs are job1, receipt1, job2, receipt2. Each log begins with the source digest. Compare the ref rows in receipt1 with the [b-file](https://oeis.org/A267121/b267121.txt) filtered to n congruent to 7 mod 8. All 1250 agree. The proof of the enumeration rule is in first.note. The minima from the second computation are summarized in twists.note. Both computations use integer arithmetic. No conclusion above the bound follows from them.

## Arithmetic

Use Lean 4.33.1 with Mathlib, compiling Twist.lean before Plane.lean in the same search path. The first lemma extracts the common squarefree factor after removing a gcd. The plane search in planes.py considers y and x or a permutation in ratio b to a and fourth factor to remaining coordinate in ratio c to d. It prints low determinant pairs with matching squarefree parts, filtered for compatibility with 7 mod 8. The last two notes rotations.note and finite.note give independent written obstructions to finite lists of transformations and planes. Neither precludes an infinite family with a bounded set of squarefree factors.

The plane of determinant 194 gives x=3u, z=2u, y=u+4b, w=6b−u for 0<u≤6b. Its norm is 15u²−4ub+52b². The fourth factor is 24y and the square root is 12uy. Lean verifies this family and examples 543 and 125855. The absence of a paired witness at those examples was observed by enumeration only.
