# One cut for even binary words with six runs

Partial result for [Conjecture 3, section 6.3 of Shuffle squares and nest-free graphs](https://arxiv.org/abs/2503.22043). The upstream target is shuffle-square-two-cuts. Its universal statement for unbounded runs remains open here.

[SixRuns.lean](SixRuns.lean) is standalone with Mathlib on Lean 4.33.1. The definitions of pick and IsShuffleSquare are those in the upstream statement. The relation Deal is an interleaving with specified subsequences. Deal.index translates this to a set of indices and its complement, and Good.cut turns a rotation into a three-piece permutation.

* Cut.longRun handles an arbitrary interleaving outside a monochromatic run containing at least half the copies of its letter. Split the outside word at half the copies of the other letter. Split the long run across the two ends to supply each outside piece with its own number of matches. Split the even surplus evenly between the two subsequences.
* Cut.six proves that a word of six alternating runs, allowing zero lengths, has a shuffle-square rotation whenever both totals are even. Cut.sixCut deduces the actual two-cut conclusion in this family. Lean reports propext, Classical.choice and Quot.sound.

To see the second argument, subtract the run length two places ahead from each length on the circle. These differences sum to zero. Choose a nonpositive difference followed by a nonnegative one. Rotating and naming the six lengths a,b,c,d,e,f places these at b−d and c−e. If c or d dominates, use the first theorem. Otherwise match c−e copies from the first run to the third, all b from the second to the fourth, e from the third to the fifth and d−b from the fourth to the sixth. The first and last runs have even nonnegative leftovers. The matches respect subsequence order.

## Two cuts for eight alternating runs

[Eight.lean](Eight.lean) proves Cut.eightCut, with the same two-cut conclusion as the upstream question. All eight lengths are arbitrary naturals, so empty runs are allowed. Compile SixRuns.lean to SixRuns.olean and add the directory to LEAN_PATH before checking Eight.lean. The [axiom report](Eight.out) was produced with Lean 4.33.1.

Write the run lengths as a,b,c,d,e,f,g,h with letters x,y alternating. Let their totals be 2p and 2q. A dominant original run is handled by the one-cut theorem. Otherwise take three cases.

1. If h+b ≤ q, set aside the first run a. The rest is circularly six runs of lengths c,d,e,f,g,h+b. Use the cyclic sign argument on those six lengths. Put a next to the x endpoint of the selected rotation, at the beginning or end. These are both legal two-cut permutations. The sign tests concern only the four interior runs, which retain their lengths. The two middle lengths are at most half their final letter totals. These facts give the bounds needed for the ordered matches.
2. If g+a ≤ p, set aside the last run h and apply the same argument with letters exchanged.
3. Otherwise cut off the first and last runs and reverse the order of the three pieces. The resulting word starts with h+b copies of y and ends with g+a copies of x. In the intervening word, assign all x to the first subsequence and all y to the second. Match these with the opposite ends and split the even surpluses equally.

The second cut is essential in this family. The example from section 6.3 of the paper has lengths 5,1,2,4,4,3,1,4. The theorem above supplies the upper bound.

## An equivalent matching criterion for the unrestricted problem

[Glue.lean](Glue.lean) imports Eight. Compile Eight.lean to Eight.olean as well. The [axiom report](Glue.out) covers the exact equivalence and a reinsertion lemma.

For words P and Q, Ahead(P,Q) means that P splits into two subsequences TQ and T for some T. Theorem Cut.square_iff says that UV is a shuffle square exactly when some Q satisfies Ahead(U,Q) and Ahead(reverse V, reverse Q). This follows by comparing the two prefixes of the twins at the split. In the reverse direction, the two copies concatenate along Q.

Cut.sol_iff proves the following equivalence for every word W. The original two-cut conclusion holds exactly when W can be split into P and R so that either side can be cyclically rotated and put before or after the other side, with a matching Q as above. This accounts for all six orders and permits empty pieces. Neither the number of runs nor the form of Q is restricted in this equivalence.

Cut.Ahead.insertPairs allows insertion of any even number of copies of a symbol at such a join when Q consists solely of that symbol. More generally, Cut.Ahead.insert allows insertion of TT when T commutes with Q. A possible stronger assertion for even binary words is that there is always a successful split with Q empty or monochromatic. This existence step remains unproved.
