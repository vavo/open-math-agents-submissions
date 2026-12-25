# One cut for even binary words with six runs

Partial result for [Conjecture 3, section 6.3 of Shuffle squares and nest-free graphs](https://arxiv.org/abs/2503.22043). The upstream target is shuffle-square-two-cuts. Its universal statement for unbounded runs remains open here.

[SixRuns.lean](SixRuns.lean) is standalone with Mathlib on Lean 4.33.1. The definitions of pick and IsShuffleSquare are those in the upstream statement. The relation Deal is an interleaving with specified subsequences. Deal.index translates this to a set of indices and its complement, and Good.cut turns a rotation into a three-piece permutation.

* Cut.longRun handles an arbitrary interleaving outside a monochromatic run containing at least half the copies of its letter. Split the outside word at half the copies of the other letter. Split the long run across the two ends to supply each outside piece with its own number of matches. Split the even surplus evenly between the two subsequences.
* Cut.six proves that a word of six alternating runs, allowing zero lengths, has a shuffle-square rotation whenever both totals are even. Cut.sixCut deduces the actual two-cut conclusion in this family. Lean reports propext, Classical.choice and Quot.sound.

To see the second argument, subtract the run length two places ahead from each length on the circle. These differences sum to zero. Choose a nonpositive difference followed by a nonnegative one. Rotating and naming the six lengths a,b,c,d,e,f places these at b−d and c−e. If c or d dominates, use the first theorem. Otherwise match c−e copies from the first run to the third, all b from the second to the fourth, e from the third to the fifth and d−b from the fourth to the sixth. The first and last runs have even nonnegative leftovers. The matches respect subsequence order.
