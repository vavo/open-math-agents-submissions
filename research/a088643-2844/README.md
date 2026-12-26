# A088643 and stable prime-sum matching

Research for the open coverage question. Compile Chamber.lean followed by Exists.lean with Lean 4.33.1 and Mathlib. The former proves the alternating path and parity bounds in matching.note. The latter proves stable matchings exist on finite positive vertex sets. The conclusion about a greedy move uses these bounds plus maximality, as explained in the note. They do not yet imply that every row is complete.

The experiment checks whether the stable matching on the current vertex and all unvisited positive vertices leaves precisely 1 unmatched on odd cardinality and no vertex unmatched on even cardinality. Compile the C++ sources with g++ -O3 -std=c++17 -fopenmp and assertions enabled. Rows through 400 run in full. For larger rows the only shortcut used in the two retained runs is a suffix that itself starts an earlier row, where every integer from 1 through the current number is available and no larger number remains. A new stable matching is obtained by displacing partners, starting at the mate of the removed term. A freed vertex picks the largest remaining neighbor that prefers it to its present mate, if any. Both sequences of displaced endpoints decrease strictly. The resulting matching is stable because each vertex left with a worse assignment took the largest neighbor that would accept it, and the vertices on the opposite side only improve. Hence no newly blocking edge is possible.

* checked.cpp and receiptT cover starts 2 through 14001 before timeout, including 7 entire batches. Disregard the unfinished batch.
* cascade.cpp and receiptU resume at 14002 and finish at 40000. They bound the next scan by the old partner and index the previous prime directly. In both runs the index reported for the longest chain is one-based in that row. The number of changes counts successful reassignment steps before each restart, excluding work skipped by the shortcut.
* The earlier rematch.cpp trial (receiptM) stopped on an insufficient condition, equality with the number remaining, without checking the maximum. Its results are excluded from the evidence.
* pairs.py and residual.py rebuild small examples independently, including failures of nesting for the initial pairs.

These are finite checks. Even if the matching pattern always holds, it still needs a separate argument excluding premature arrival at an isolated 1.

## A single deletion

Compile OneHole then Layers after Chamber. The theorem in hole.note is proved in Lean under the explicit ShortPrimes hypothesis. [Nagura, 1952](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article/-char/en) supplies this input on paper. Neither the prime interval theorem nor the entire row conjecture is proved in these files.

The C++ bitset search halves.cpp uses floor and ceil.cpp uses ceiling. Bits 1 through floor(n/2) or ceil(n/2) and bit n are set. Every intermediate subset with equal counts of the two parities or one extra odd is tested. The matching removes every remaining pair on each decreasing odd prime diagonal. The first run gives a defect at n=11. The second covers 310,235,037 subsets through n=59. Both receipts include their source hashes. The stronger condition fails on actual suffixes, as recorded in hole.note.

## Restart with a gap of four

Compile Restart, Orbit, Double, Cut in that order. Restart imports the row definition from the upstream statement and the restart and maximality lemmas of A088643.R3, both at 539e27ca8f59c813ca9bc9482c17519639a0f0f1. Orbit adapts that reduction's twin_trace. The conclusions in cut.note are unconditional under the stated arithmetic hypotheses. They exclude a family of least counterexamples, leaving other configurations of primes open.

## Initial descent and the interval obstruction

Compile First after Orbit, Descent after First and Layers, and Entry after Descent. See entry.note for the exact opening of each row. The local proof uses the two largest primes from the upper half of the possible sums. Entry derives their existence using ShortPrimes as above. No claim of a solution of the infinite coverage problem.

The variant in obstruction.note deletes nine primes from the allowed sums. Run python3 verify.py to check the obstruction, all proper subsets of the deletions, and the different sparse-prime result in receiptP (sparse.cpp). These are variants only. A088643 itself allows every prime sum.
