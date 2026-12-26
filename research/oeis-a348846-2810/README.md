# A348846

Partial results on the conjectured cubic bound. The main written estimate is in poly.note, with the computational findings and the counting invariant in rows.note. No full solution is claimed.

To check Marks.lean use Lean 4.33.1 in a Mathlib environment with the current directory on LEAN_PATH. Place the upstream statement in oeis-a348846.lean and the upstream reduction in R2. The source revision is 84c226423ddd826af5e2628977771286bbab725e in lefttosolve2/open-math-agents. Run buildbase.sh in bash to generate Support.lean, then run lean -o Support.olean Support.lean and lean Marks.lean. The script keeps the relevant portion of the upstream reduction by Draconna and makes its private lemmas accessible. The counting lemma checks with propext, Classical.choice and Quot.sound. The estimate using the prime number theorem has not been formalized.

Compile rows.cpp with g++ -O3 -std=c++17 and run it with assertions enabled. The header and rows in receiptQ are its output. Rows starting with a prime report counts at its cube. End rows give the last fixed point and the last time with fewer exterior arrivals than slots, through 1009³. The largest-prime sieve and row state take about 1.5 GB.

## Threshold analysis

See threshold.note for the sharper analytic bound and the restricted sample condition. Run python3 root.py for the rational bracket and python3 check.py for source and output consistency. The sample sweep in samples.cpp uses the same column recurrence as rows.cpp, with a sliding count at every relevant integer X. Recompile with the same flags as rows.cpp. See sample.note for results. The earlier draft run solsamples348846-1798278862 overflowed at small primes and is excluded. Only the corrected run in receiptB is used.

## Exact recurrence and parity

After building Support.olean, run these commands with the same Lean environment.

    lean -o Record.olean Record.lean
    lean -o Balance.olean Balance.lean
    lean Transfer.lean

The checked upstream blob IDs are 967c01f453241c149f6efe710762832b1d601cf8 for the statement and 8665e69d065c650e026a22c3b79203f8aa3f8fed for R2. See record.note for the characterization and proof structure. The requested cubic cutoff is still open. The independent scan in parity.cpp outputs counts for the three cases of the criterion. Run python3 parity_check.py to check the saved receipt and compare with the earlier sweep. The numerical computation itself is outside Lean.

## Bounded-depth exclusion

Intervals.lean verifies the two local interval images for the relaxation in layers.note. Compile it after Record.lean. The finite calculation in layers.cpp uses depth d−1 entries stored in place, visiting primes in increasing order so that all larger columns still hold their previous results. The earlier relax.cpp chooses a particular permitted continuation at each sampled coindex for p=997. Only layers.cpp propagates the full ranges at p. Compile both as for rows.cpp. Run python3 layer_check.py to check saved hashes and numerical consistency.

## Removing dependence on the unknown sequence

After the preceding steps, compile Transfer.lean to Transfer.olean, then run

    lean -o Depth.olean Depth.lean
    bash finishbase.sh
    lean -o Tail.olean Tail.lean
    lean Cubic.lean

Depth.lean proves an arithmetic bound independent of the initial bits. Tail.lean is generated from the remainder of the same R2 reduction. Cubic.lean uses its cutoff and witness to prove an equivalence to a Boolean test per prime. No assumption about the test passing is included in the proof of equivalence. The universal test remains open. The bound is far too large for brute force.
