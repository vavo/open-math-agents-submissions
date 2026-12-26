# A293190 • Short intervals between perfect powers

Bounded computation for part (i) of Sun's conjecture. There are 2,917 consecutive pairs of positive perfect powers a < b with b ≤ 2^105 and b − a ≤ 4096 in this enumeration. Each closed interval has a certified witness z with 2z² − 1 prime. This leaves wider intervals and larger powers open. No Lean verdict.

The C++ search includes squares, cubes, and powers with odd exponent ≥ 5. Within each family, adjacent distinct entries suffice. Between families, a consecutive pair must be nearest in the relevant direction. When an endpoint belongs to both families, the same-family search covers a missed neighbor on the lower side. Floating root estimates are corrected with integer comparisons. Sorting the endpoints from the resulting short pairs discards any pairs with an intervening power since every shorter consecutive subinterval is also found.

Job solgaps293190-1798270233 finished in 139.489 seconds on eight CPU threads. The saved output is receipt1. Rerun with a C++17 compiler supporting unsigned 128-bit integers and OpenMP.

    g++ -std=c++17 -O3 -fopenmp gaps.cpp -o gaps
    ./gaps > intervals.txt
    python3 verify.py intervals.txt new.json
    python3 audit.py intervals.txt new.json

To audit the saved computation with assertions enabled, run

    python3 audit.py receipt1 cert.json
    python3 narrow.py

The probable-prime test only filters candidates. The verifier uses 2z² − 2 = 2(z−1)(z+1) to build Pocklington certificates. The audit rechecks divisibility, the strict square-root bound, the modular powers and gcds for each prime divisor of the certified factor, and primality recursively with trial division at the leaves. It shares the interval parser with the generator.

In [8158³,736844²] the only witness is 542939080335. The certificate for 589565689910031167424449 uses F = 51639631 × 184211² with base 2 for both primes. The other 24 values fail a necessary base-2 strong primality test.
