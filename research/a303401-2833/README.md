# A303401, 26 December 2026

Partial results for the open positivity question in [OEIS A303401](https://oeis.org/A303401).

* Gate.lean was checked with Lean 4.33.1 and the project Mathlib. Pentagonal.candidates produces bounded starting exponents with a period-500 family for the 625 condition in [the last reduction](https://github.com/lefttosolve2/open-math-agents/pull/364487). For each member whose shift fits, the quotient t also satisfies 11 ∤ 12t+1. Proving that 24t+2 is a sum of two integer squares for a suitable member remains open.
* pairs.cpp needs g++ -O3 -fopenmp -std=c++17 and 8 GiB of RAM. See range.note and receiptQ. The CUDA job in pent.cu stopped at its memory guard. It contributed no numerical results.
* exceptions.cpp with C++17 and unsigned 128-bit arithmetic supplies the finite sieve in local.note. That argument is independent of Lean.
