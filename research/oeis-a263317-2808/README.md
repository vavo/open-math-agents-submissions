# A263317, square abundancy collisions

The [OEIS conjecture](https://oeis.org/A263317) has two requirements. Distinct rational abundancy ratios on squares are necessary and sufficient for the unbounded prime condition. For a fixed finite prefix of distinct ratios one can avoid the finitely many prime divisors of the cross differences. The cutoff at n² is a separate problem.

## Result

Any collision between different roots has an odd prime with unequal exponents where the larger prime power exceeds one million and the larger exponent is at least two. See bound.note and million.note for the argument. The number and size of factors of exponent one are unrestricted. This is a partial result. Only the two local statements in Descent.lean were checked in Lean 4.33.1.

## Exact verification

Run the following commands in this directory with Python 3 and assertions enabled.

    python3 certify.py
    python3 analyze.py 1000000

The first verifies the SHA-256 digest of the worker source in receiptM, all recursive primality certificates in lucas, and coverage of every prime in the returned table. The second regenerates the higher powers by trial division, checks coverage under descent and all factor products, and runs the valuation elimination. Expected output is in analysisM. Each forced column must have coefficient zero in any signed relation with coefficients bounded by one.

To regenerate the data, compile million.cpp with g++ -O3 -std=c++17 -fopenmp. The receipt from the pod wraps that output in two initial and two final lines. Compile verify.cpp with a C++17 compiler and pass it the whitespace-separated integers from just the worker's rows to regenerate lucas. Neither the worker nor the certificate generator is required to verify the archived result. No external Python dependencies.
