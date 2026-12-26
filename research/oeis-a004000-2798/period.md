# A conditional result for A004000

**Computer-assisted, outside Lean.** Suppose that for every sufficiently large t the set of digits present at t+2 equals the set at t. The multiplicities are unrestricted. Under this hypothesis, the trajectory cycles or joins the trajectory of 1.

After the first step every term is sorted and has no zero. In a noncycling orbit lengths tend to infinity since a bounded set of lengths contains only finitely many states. In particular a digit eventually occurs at least three times at every step, though the digit may vary.

## Reproducing the finite argument

Compile `c++ -O3 -std=c++17 gapgraph.cpp -o gapgraph`, then run `python3 period.py` with assertions enabled. Compare to period.out. Only standard libraries are used.

Take a sorted multiset. The pairs of digits summed from the units end are given by taking a smallest and largest digit and removing one of each until a central block is reached, then reflecting the pairs on the other side. Each run of identical extreme pairs exhausts at least one of the two extremes. The three choices in the recursion remove the smaller digit, the larger digit, or both. If one digit remains, its entire central block is processed once. An empty middle is allowed. This lists every pair pattern, including odd lengths.

For a fixed raw pair sum s the outgoing carry is constant after one column since c maps to floor((s+c)/10), an idempotent map of {0,1}. Truncating each block to M+1 columns therefore preserves all digit multiplicities capped at M, both on input and output. It preserves the final carry. Length gain equals final carry minus the number of zero digits. Truncation can only increase that gain, and for M=3 the three categories negative, zero and positive are preserved. A deleted zero would already have at least three copies left in the block. These facts also apply when the same pair block occurs on both sides with possibly different incoming carries.

## Filters

1. At M=1 the graph has 9442 edges. On a fixed pair of supports a positive two-step gain must be possible, else length stays bounded. There are 62 such oriented pairs. The code checks there is no pair allowing gain one in both directions.
2. For these pairs compute the graph at M=3. Keep every attainable gain sign for each truncated edge and discard states without a saturated count. Delete edges without a possible predecessor or successor repeatedly. A finite prefix is irrelevant because any infinite walk on a finite graph eventually uses only recurrent edges. Thirteen pairs remain. The pair 378 / 1267 has bounded length. The pair 567 / 1234 is covered by low.note. For all remaining pairs each surviving step has nonnegative gain and every reverse step has gain zero.
3. For these edges expand every positive block length into one of 1,2,3,4+z with z a nonnegative integer. Only the last case has a free variable. The code checks its steady output is nonzero. A mirrored block with raw sum 9 could emit distinct steady digits on its two sides only if one side emitted zeros, excluded here by the nonnegative gain check. Hence each free variable adds one copy of each extreme on input and two of the steady digit on output, or one on each side of the equation for a central block.
4. For successive steps equate the nine output counts of one with the nine input counts of the next, using common variables for the two faces of each step. The integer row elimination rejects only necessary contradictions, such as an inconsistent constant row, a failed gcd divisibility test, or a nonnegative combination forced negative. A surviving set of equations need not have a solution. Remove transitions without compatible continuations, with windows up to six steps. Any actual infinite tail must survive these filters after a finite prefix.

## Remaining pairs

Four pairs disappear. For 23789 / 1267 a positive increment requires odd input length and there are no negative increments, so it can occur at most once. For each of six other pairs the output table lists a digit on each side. Along the retained transitions its count at least doubles in passing to the indicated digit on the other side, in both directions. The program checks this on constant vectors and every free coefficient. The initial count is positive, and length grows by at most one per step, a contradiction.

This proves only the conditional claim. A trajectory can change support from one two-step interval to the next. The graph admits many such paths even after truncation, and their compatibility for arbitrarily long intervals remains unresolved.
