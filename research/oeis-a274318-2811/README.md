# A274318, partial results from 26 December

The target asks for every positive symbol on the main diagonal. Neither result proves that claim.

* Base.lean copies the upstream definitions at d9f1eba1d76f9d52a08073ca1aaf29de0fbde64a with smaller imports. Barrier.lean proves the upper gap estimate conditional on inequalities only at successive occupied cells in one column. In the Lean 4.33.1 Mathlib environment compile Base then Barrier with this directory in LEAN_PATH. Verify.lean prints the axioms.
* bound.note explains that estimate. paired.note proves on paper that if a symbol misses signed diagonals of both parities, it misses at most four. The latter argument needs no growth hypothesis. It does not exclude a lone missing zero.
* queens.cpp places symbols in ascending order within each column, at the least available row for each. Earlier same-line cells are exactly the smaller rows in this column and the attacking cells in earlier columns. Consequently this computes the positions for the exact rule. jobQ and receiptQ record the 48-layer search. Each checkpoint reports maxima and minima over all prefixes through that column. No finite sample proves the estimates.
