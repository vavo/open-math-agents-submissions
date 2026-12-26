# MO 330240, cubic trace descent

Research for the secondary question in [Example 2](https://mathoverflow.net/questions/330240). The exact target remains open.

Read correction.note alongside one.note. The reduction uses desk notes 1840826 and 2784508. Under those matrix formulas, the kernel of C is trivial iff the kernel of S² X S (I+W S²)⁻¹ S is trivial. The elimination is valid on unrestricted formal coefficient sequences. The resulting test is still infinite.

Descent.lean checks the block square and elimination with explicit algebraic hypotheses on additive maps. It uses the corrected W in the second component. It does not construct the trace matrices or prove the root statement. Descent.out records the final Lean 4.33.1 axiom printout.

chains.py and alg.py calculate finite sections using integers as binary vectors. Run python3 reproduce.py to compare the finite kernels for the claimed minimum-order test.

## Binary pivot reflection

inputP.cpp checks the reflection of each highest-column pivot through row 3q−3 for powers of two q from 4 through 131072. It stores the two nontrivial residue blocks separately. With m=3i+2s, n=3j+s and s in {1,2}, the matrix entry is the parity of binom(2i−j+s,2j−i). The class s=0 is triangular with unit diagonal. The original sequence has A(i+2) in the s=2 row, using its generating function x²/((1+tx)³+tx²). These are finite computations. See receiptP for the input checksum and checkpoint counts. They do not imply a proof of reflection or of eventual coverage.

## Binary recurrence

Core.lean imports Init alone. BinaryTrace.criterion proves an equivalence on all infinite Boolean sequences, using U(f) at index m for the dot product with R_m (R_0=1, R_1=0, R_2=X, R_(m+3)=X R_(m+1)+X³ R_m). It derives the binary and fourth-section equations directly from the recurrence. It proves that a nonzero kernel is equivalent to a lift with U a nonzero, and proves the converse by interleaving. Either b or c can be zero in this Lean theorem. The paper argument in lift.note instead requires b nonzero. The stronger combined formulation follows on paper when E is injective on the kernel (moments.note), by taking the first nonzero degree of a minimum-order trace obstruction. The formal theorem does not assume any trace-branch facts.

The restriction to column indices 3j+2 and row indices 3i+4 of R is the matrix for A(i+2). The formal link to the polynomial span, and the exclusion of every lift, remain open.
