# A394514, last departures

Use Lean 4.33.1 with Mathlib. Compile Base, Departure and Last in order. Base adapts the merged statement, reduction and H1 proof from lefttosolve2/open-math-agents (main d4d72260b917098d0e812ca4d8a59c98c5503dc7) with smaller imports. The remaining modules contain the new work. Departure.term k starts with the second OEIS term, so index i in depart.note corresponds to k=i-2.

exits.cpp computes the first twelve million terms, using predecessor pointers for the small prime factors. Build with g++ -std=c++17 -O3 and assertions on. receiptE contains the output, including the job's source hash. S gives parity (2 for both), index, five terms starting one before it and smallest prime factor. L gives the prime, visit count at first rise, index of the centre and three terms. U lists long delays still unresolved at the cutoff. Prefix extrema do not imply the same extrema persist in the infinite walk. The comment about the size cutoff in exits.cpp should read N/10 as in the code.

The conjecture remains open. These are local Lean checks and experiments only.

Next compile Run, Bridge and Space. The precise block restriction and the multiplicative spacing theorem are stated in chain.note and slope.note. The interval result holds without an omission assumption.

Echo and Return each import Run. The two bounds in echo.note use only the three standard axioms. gaps.cpp and receiptF tabulate first exits from the record band on the strand containing the record. The G columns give the record index, q, j, gap, next term, drop after two steps, number of high steps followed, maximum drop, first prime centre step or zero, largest least prime factor among centres, final high-strand term and its preceding centre. Only records with q prime, q>j and gap>j are logged. Filter further to gap>2j for the first theorem. The arithmetic uses signed integers within the original limits. The sequence sample is finite.
