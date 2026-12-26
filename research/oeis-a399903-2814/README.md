# A399903 greedy grasshopper

Partial results, 26 December 2026. Infinite recurrence of the permanent omissions is still open.

Compile Base, Blocks, Gaps, Starts in order under Lean 4.33.1, Mathlib and the current directory in LEAN_PATH. Base contains the exact definitions from upstream 0121115aced03b30873513a9429f2a7875cce160 with reduced imports. The lemma hole in Gaps takes any set containing every future prefix, including zero. Use freePrefix for desk note 3182868, or futurePrefix from Starts to discard all positive candidates below the new row start, which improves the test.

front.cpp computes through zero-based row 2400. Row r is populated through triangular number T(9600−r). Earlier rows have an extra triangular step of coverage. If a helper reaches a sum at most T(m), its target is at most m as k−1 smaller entries are already used, and the second test is within T(m+1). The first pair for positive r uses the previous first pair as a lower bound, justified by start_mono and the consumption of both values. Any unclaimed sum below the new start is permanently missed. jobF and receiptF record the computation. The triple count is the number of times the position two above a start was available. cleanMax counts the longest run of starts with no additional omission. The data are finite and have no official Lean verdict.

distance.cpp checks the sharper test described in trimmed.note (desk 3183019). It uses row cutoffs T(4800−r) with r from 0 to 1200. For each r>0 it scans the first 128 positive candidates and one extra point for the right neighbor. Before inserting the differences ending at X, it checks the smaller of the two adjacent gaps against the first missing positive distance. Only the earliest certificate for each X is counted. The final assertion checks that no certified X was used. The jobDerr receipt records an initial output-string compilation failure. jobD and receiptD are the corrected run.

## Triangular offsets

Charges.lean and Prefix.lean compile after Blocks. Theorems charge and cut_charge verify the helper cost bound and the sum over all completed blocks in desk note 3183147. The rest of bands.note, including the bound by 3000 times the squared row index and eventual periodicity, is a written argument. Those claims have no Lean verdict.

## Second targets

Waiting.lean imports Starts. Its second lemma verifies the local identity at an overtaking. Desk note 3183422 gives the written ordering argument and a consequence for unused positions up to the next second target. The file overtake.cpp checks for inversions up to row 1200, with the same staggered cutoffs as distance.cpp. jobP and receiptP are the job ID and output.
