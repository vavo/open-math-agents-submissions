# MO 146589

Partial results on the switched Subbarao congruence. The full problem is open. No submission or credit is claimed.

Local Lean 4.33.1 using the upstream Mathlib dependencies. Compile Tail, Gap, Bound, Actual, Separation in that order. Gap.separate starts from the exact congruence with distinct primes p=x−h, q=x+h and proves x⁴ ≤ 4096(x+h²)³ when x≥32 and n=p²q². The derivation appears in gap.note (desk 3171938). Tail.complement checks the two square-completion identities used in the prime search.

The search covers bases b*r² with b in {1,2} and 2≤r≤1000000, alone and times p^e with p an odd prime coprime to the base and e positive odd. No additional bound on p or e. See sieve.note (desk 3171858). It is computational evidence only. short.py uses the existing SymPy installation. Compile powers.cpp with g++ -O3 -fopenmp -std=c++17. Both receipts include elapsed timestamps and SHA-256. audit.py checks receipt hashes and candidate counts, then independently recomputes the original test on the 300 remaining integers. Neither job used a GPU.

Quartic.lean followed by Growth.lean checks a second restriction from the original congruence. Quartic.growth proves p⁸ < 81 q⁷ for n=p²q with distinct primes and q≥1000. See quartic.note. The proof uses no computed data. It reduces the congruence to a quartic in an integral variable, bounds the nine small inputs directly and uses positivity after translating by ten.

The discovery computation used aux.py and explicit.py (receipts 5 and 6). The first run (planes.py, receipt 3) was inconclusive. dims.py (receipt 4) diagnosed excess constraints from multivariate remainders, fixed by univariate reduction in p. These exploratory runs are unnecessary to check either theorem.
