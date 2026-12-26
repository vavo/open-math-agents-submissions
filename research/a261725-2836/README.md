# A261725, exits and returns

Partial results on [A261725](https://oeis.org/A261725). Walk.lean uses the upstream definitions and the parent lemma from manolosake's desk note. The three new theorems are checked in Lean 4.33.1. See bound.note for the argument. The generated file intentionally ends before the conjecture.

* orbit.cpp exhausts finite decimal starts and studies the functional graph of restarting at the last visited point. See orbit.note.
* stack.cpp starts in the bottom layer of ten, using the smaller box as columns. On entering a column at level y, let z be the old number of used levels. Levels exactly 0 through z−1 were used. Greedy immediately takes every downward step to level z. Mark y+1 levels used. Take the least low neighbour with height at most z. When none exists, ascent is possible only if y=z and a level remains. Otherwise the scan stops. This maintains the initial-interval invariant at each column between compressed steps. Each new maximum level measures the previous truncated scan. Runs stop early on full bottom coverage, so the trap counts exclude later traps after coverage.
* Build both with g++ -O3 -std=c++17 -fopenmp on Linux. The receipts include source hashes. The stack experiment only covers starts below the first level boundary. It cannot be extrapolated to all starts.

## Counting returns

Odd.lean imports Walk and proves an injection from later exits to the unused values in the five odd leading-digit bands. See odd.note. For the finite comparison, bands.cpp follows the original recurrence up to the first crossing of each power of ten through one billion. The receipt R records both exception budgets and the smallest omitted value for each prefix. The experiment establishes finite counts only.
