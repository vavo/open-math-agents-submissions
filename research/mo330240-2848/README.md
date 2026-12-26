# MO 330240, cubic trace descent

Research for the secondary question in [Example 2](https://mathoverflow.net/questions/330240). The exact target remains open.

Read correction.note alongside one.note. The reduction uses desk notes 1840826 and 2784508. Under those matrix formulas, the kernel of C is trivial iff the kernel of S² X S (I+W S²)⁻¹ S is trivial. The elimination is valid on unrestricted formal coefficient sequences. The resulting test is still infinite.

Descent.lean checks the block square and elimination with explicit algebraic hypotheses on additive maps. It uses the corrected W in the second component. It does not construct the trace matrices or prove the root statement. Descent.out records the final Lean 4.33.1 axiom printout.

chains.py and alg.py calculate finite sections using integers as binary vectors. Run python3 reproduce.py to compare the finite kernels for the claimed minimum-order test.
