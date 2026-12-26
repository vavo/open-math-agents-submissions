# A399903 greedy grasshopper

Partial results, 26 December 2026. Infinite recurrence of the permanent omissions is still open.

Compile Base, Blocks, Gaps, Starts in order under Lean 4.33.1, Mathlib and the current directory in LEAN_PATH. Base contains the exact definitions from upstream 0121115aced03b30873513a9429f2a7875cce160 with reduced imports. The lemma hole in Gaps takes any set containing every future prefix, including zero. Use freePrefix for desk note 3182868, or futurePrefix from Starts to discard all positive candidates below the new row start, which improves the test.

front.cpp computes through zero-based row 2400. Row r is populated through triangular number T(9600−r). Earlier rows have an extra triangular step of coverage. If a helper reaches a sum at most T(m), its target is at most m as k−1 smaller entries are already used, and the second test is within T(m+1). The first pair for positive r uses the previous first pair as a lower bound, justified by start_mono and the consumption of both values. Any unclaimed sum below the new start is permanently missed. jobF and receiptF record the computation. The triple count is the number of times the position two above a start was available. cleanMax counts the longest run of starts with no additional omission. The data are finite and have no official Lean verdict.
