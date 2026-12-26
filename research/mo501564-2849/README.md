# MO 501564 — simultaneous Pell obstruction

[Original question](https://mathoverflow.net/questions/501564). The general polynomial problem remains open.

Lean 4.33.1, Mathlib. Compile Barrier.lean before Two.lean. The two .out files record the axiom checks. In the search for a definition with just two integer witnesses, each assertion being tested has form X² − D(n) Y² = 1. See paper.note for the construction.

PellBarrier.simultaneous gives a common input killing every nontrivial residue test for any finite list of linear discriminants with slopes in two positive integer square classes. Use p and q equal to the two squarefree parts. The index types may be empty. Enlarging the modulus by a positive multiple gives arbitrarily large such inputs. No claim is made for three or more square classes, or for unrelated polynomial families.

## Moving from a negative input to arbitrarily large positive inputs

Compile Negative.lean and then Transfer.lean after Two.lean. Their outputs record the axiom checks. PellBarrier.miss assumes each extra predicate excludes all triples congruent to (r, ±1, 0) modulo a common positive m at one sufficiently negative r. For every sufficiently large threshold T it gives a common n ≥ T missed by all the restricted Pell equations.

The first family now starts at D(r) = −b < −1. For D = (bt)² − b the least positive unit has coordinates (2bt² − 1, 2t). Indeed x² = (bty)² − by² + 1 forces x ≤ bty − 1 for positive x,y, hence y ≥ 2t. The second family starts at R ≥ T as before.

Application in prose. Suppose extra conditions are positive Boolean combinations of integer polynomial equations and divisibility tests B | A with B nonzero at both trivial triples for this r. Each failing equation stays false modulo |value| + 1. For a failing divisibility test, take the modulus |B(r,±1,0)|. Every nearby B is divisible by this modulus while the nearby A is not. Taking a product of all required moduli gives the Reject hypothesis whenever both trivial triples fail each branch. In particular this covers integral inverse images under affine transformations of the two witnesses with polynomial coefficients in n and nonzero determinant at r, by Cramer's rule. A denominator that vanishes along a trivial section is outside this argument.

## Other right-hand sides

Compile Norm.lean after Transfer.lean. The Lean theorem smallNorm gives a direct descent for D=(bt)²±b, b>1, t>0, 1−b<C<b. Any solution x²−Dy²=C has C=a², x≡a and y≡0 modulo t. For the application to finite lists take the starting negative input sufficiently negative for all the constants, and the threshold sufficiently positive for the second family. In the previous construction each t is a positive multiple of m. This gives the same local rejection obstruction with trivial points (r,a,0) for all integral a satisfying a²=C. For example a fixed positive factor A in the proposed descent equation A u²−(D/A)v²=±1 gives x=A u, y=v, C=±A. A fixed positive nonsquare factor cannot supply a solution at the forced inputs. The result does not control factors growing with the input.

[Witness heights](Heights.md) gives a separate written argument for arbitrary polynomials. For every exponent below 19/35, a positive proportion of inputs would have to use witnesses exceeding that power of the input. The proof uses fifth divided differences, interpolation on rows and columns, and a quadratic residue obstruction. For the Jacobi identity see [quadratic reciprocity](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html).
