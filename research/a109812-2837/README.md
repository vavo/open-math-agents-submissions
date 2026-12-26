# A109812, improving the recurrence estimate

This branch contains partial work on [A109812](https://oeis.org/A109812).

- first.note and prop.note give a written refinement of the mask convolution from [the merged proof](https://github.com/lefttosolve2/open-math-agents/blob/448ac8d390783863306052dd6dff5f5e4bd84433/proofs/oeis-a109812.R2.H1.R2.H1.lean).
- Discount.lean checks the induction that propagates the second-level gain, assuming the stated recurrence data. It also checks the arithmetic improving 3.251 to 3.24. The application to the greedy sequence is on paper. A logarithmic factor remains.
- charge.cpp uses the previous A109812 record generator. In each fall x,y,z with z<x, for each bit gained by z compared with x, charge the earlier mask obtained by deleting that bit from z. The maximum load is 9 through the first visit of 2^24. For gains of two bits or more, choosing one least-loaded predecessor per fall instead has maximum load 3. That second rule only counts events. Neither measurement bounds the total gain across all prefix lengths. Build with g++ -O3 -std=c++17. receiptP includes the source hash and run log.
