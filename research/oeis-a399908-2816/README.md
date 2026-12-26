# A399908 greedy quasi-barrycade

Partial work on 26 December 2026. The conjecture is still open. See desk notes 3183808 and 3183809 for the argument on paper improving the sufficient finite test from a quartic cutoff to order r^(5/2).

Compile Base, Banded, Interrupt, Clean in that order with Lean 4.33.1, Mathlib and the current directory in LEAN_PATH. Base uses the exact definitions in upstream 128f917a0e3ff068ff6dac4a8bf09995334d28f6 with reduced imports.

The checked local results are the alignment of each remaining small hole with an earlier offset, a lower cost for interrupting a record before the next large step, and strict offset decrease plus record growth on a clean transition. They assume the earlier rows' triangular description above the indicated height. Each prints its axioms. The propagation across rows, numerical cutoff and counting of runs are on paper. Use the safe bound y <= t+1+r(1+sqrt(2y)) for general intervals in record.note, since b hits force only b-1 gaps. No official checker verdict.

A test for each row separately does not imply simultaneous avoidance up to the stated cutoffs. That implication would require a separate proof.

Rank.lean and Diagonal.lean compile after Banded. They prove the free-site rank, clearance, diagonal and doubling estimates of desk note 3183979. The bound of 5L exceptional rows in a dyadic interval is on paper. This argument needs no assumption about how any earlier row ends.

Middle, Range, Window in that order follow Diagonal. They prove the unconditional bounds in note 3184477 under exact greedy. The conditional asymptotic interpretation is on paper. The estimates leave a gap for near-linear indices, near the predicted omission and after it. No full proof.
