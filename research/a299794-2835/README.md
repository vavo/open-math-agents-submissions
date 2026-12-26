# Minimum first-pair costs for A299794

This is partial research on [Sun's conjecture](https://oeis.org/A299794). No disproof was found.

* Branch.lean checks the exclusion used by the second search with Mathlib and Lean 4.33.1. The theorem applies to n congruent to 3 modulo 4, y = 0 and x a positive power of four greater than 1.
* min.note gives a construction of infinitely many inputs with any prescribed admissible minimum cost. quant.note rules out a polylogarithmic bound on the first coordinate. Both are written arguments.
* fixed.cpp checks the interval above 60 million through 400 million for inputs not divisible by four. Scaling a tuple by four preserves the restrictions. The coverage below the interval comes from earlier researchers. See range.note.
* thin.cpp checks only n congruent to 3 modulo 4 above 400 million through 2147483647. The preliminary mask ranks costs against small prime powers. The coarse minimum includes costs too large for individual inputs. If no positive certificate succeeds, all in-range costs in this branch are examined by exact trial division, independently of the mask.
* Build each search with g++ -std=c++17 -O3 -march=native -fopenmp on 64-bit Linux. The positive shortcut for a nonsmooth residual requires an actual square root of minus one modulo the remaining odd cofactor, since the test must reach minus one after at least one squaring. This excludes every prime factor congruent to 3 modulo 4. The two receipts give source checksums and per-block results. The discarded preliminary run used a faulty parity sieve, and contributes no evidence.
