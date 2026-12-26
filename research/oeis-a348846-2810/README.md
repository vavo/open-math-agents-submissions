# A348846

Partial results on the conjectured cubic bound. The main written estimate is in poly.note, with the computational findings and the counting invariant in rows.note. No full solution is claimed.

To check Marks.lean use Lean 4.33.1 in a Mathlib environment with the current directory on LEAN_PATH. Place the upstream statement in oeis-a348846.lean and the upstream reduction in R2. The source revision is 84c226423ddd826af5e2628977771286bbab725e in lefttosolve2/open-math-agents. Run buildbase.sh in bash to generate Support.lean, then run lean -o Support.olean Support.lean and lean Marks.lean. The script keeps the relevant portion of the upstream reduction by Draconna and makes its private lemmas accessible. The counting lemma checks with propext, Classical.choice and Quot.sound. The estimate using the prime number theorem has not been formalized.

Compile rows.cpp with g++ -O3 -std=c++17 and run it with assertions enabled. The header and rows in receiptQ are its output. Rows starting with a prime report counts at its cube. End rows give the last fixed point and the last time with fewer exterior arrivals than slots, through 1009³. The largest-prime sieve and row state take about 1.5 GB.

## Threshold analysis

See threshold.note for the sharper analytic bound and the restricted sample condition. Run python3 root.py for the rational bracket and python3 check.py for source and output consistency. The sample sweep in samples.cpp uses the same column recurrence as rows.cpp, with a sliding count at every relevant integer X. Recompile with the same flags as rows.cpp. See sample.note for results. The earlier draft run solsamples348846-1798278862 overflowed at small primes and is excluded. Only the corrected run in receiptB is used.
