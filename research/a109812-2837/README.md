# A109812, improving the recurrence estimate

This branch contains partial work on [A109812](https://oeis.org/A109812).

- first.note and prop.note give a written refinement of the mask convolution from [the merged proof](https://github.com/lefttosolve2/open-math-agents/blob/448ac8d390783863306052dd6dff5f5e4bd84433/proofs/oeis-a109812.R2.H1.R2.H1.lean).
- Discount.lean checks the induction that propagates the second-level gain, assuming the stated recurrence data. It also checks the arithmetic improving 3.251 to 3.24. The application to the greedy sequence is on paper. A logarithmic factor remains.
- charge.cpp uses the previous A109812 record generator. In each fall x,y,z with z<x, for each bit gained by z compared with x, charge the earlier mask obtained by deleting that bit from z. The maximum load is 9 through the first visit of 2^24. For gains of two bits or more, choosing one least-loaded predecessor per fall instead has maximum load 3. That second rule only counts events. Neither measurement bounds the total gain across all prefix lengths. Build with g++ -O3 -std=c++17. receiptP includes the source hash and run log.

## Accounting for mixed blocks

Mixed.lean is self-contained over Mathlib. It includes earlier lemmas for A352920 and the equivalence with the positive-index definition of A109812. Walk.mixed charges outputs in a specified positive block to earlier complementary residues. See mixed.note for the precise statement.

The first and second models in model.note and second.note are examples for specific weakened conditions. Both fail the real greedy rule. obstruction.py builds small instances, checks submask order and complementary pairs, and tests selected inequalities from the written arguments. With a smaller stride than M the first model's scalar check uses a sufficient bound, without constructing the full set. The actual sequence still has no proved uniform linear bound here.

## Order of successors

Order.lean imports Mixed.lean. Walk.nextStrict says that proper submask inclusion orders both the arrival indices and the numerical values of the next terms. Walk.noMatch gives the antichain law when two edges have the same bitwise union. The interval model and its quantitative exclusion are written arguments in third.note and strict.note. All three modules checked locally with Lean 4.33.1. No submission checker was run for the partial results.

## Counting across blocks

Bands.lean imports Mixed.lean. Lean checked Walk.nesting, Walk.bandUpper and subsequently Walk.bandLower with the standard axioms. For the last bound, it is enough that the lower complement of every residue occurring in the specified block is present. A complete lower block suffices. The resulting exclusion in shape.note is a written argument. The bounds leave open the case of missing complements and many consecutive high terms.
