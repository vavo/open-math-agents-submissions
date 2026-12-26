# Signed differences in Kimberling's walk

[OEIS A257885](https://oeis.org/A257885). The partial theorem in Coverage.lean proves that every positive magnitude occurs, for all nonnegative starting vertices and arbitrary integer initial differences. The signed claims require additional work. See signed.note for the argument.

With Lean 4.33.1 and the project's Mathlib on LEAN_PATH, include the current directory on LEAN_PATH and run the following commands.

    for f in Base Sums Pair Density Signs Coverage Prefix Visit Window Long Bound Surplus Holes Interior; do lean -o "$f.olean" "$f.lean" || exit 1; done

Base.lean contains the [upstream definitions](https://github.com/lefttosolve2/open-math-agents/blob/0e27c95cd5f4eb44ae96cbdbdf9adbb2e295cc32/statements/oeis-a257885.lean) with the open theorem omitted and the [R1 lemmas](https://github.com/lefttosolve2/open-math-agents/blob/0e27c95cd5f4eb44ae96cbdbdf9adbb2e295cc32/reductions/oeis-a257885.R1.lean) preceding the open steps. The imports are trimmed. No open problem is used as an assumption. Coverage.out reports the transitive axiom dependencies. The desk discussion of a translate pairing by Mapika in A257885 informed the last step.

Bound.lean gives the uniform index bound 12288t+4113 for one of the two signs. See prefix.note and bound.note for the estimates. Bound.out lists the axioms.

Surplus.lean proves a sufficient prefix condition for both signs. The two CPU searches lag.cpp and return.cpp have receipts receiptP and receiptQ. Run replay.py to check the extremes independently. ReplayQ.py also checks the seeds (0,100), (0,2), (1,0) at two horizons. These finite computations do not certify the full conjecture.

Interior.lean proves a finite obstruction to narrow bands. The general growth argument in width.md is a written proof.
