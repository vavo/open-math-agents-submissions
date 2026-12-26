# Zorach triangle, A035312

Work toward the permutation conjecture. The unconditional pairing lemma and conditional bounds are described in window.note and narrow.note. These do not yet resolve the root.

Compile Zorach, Pair, Window, Filter in order with Mathlib for Lean 4.33.1. Zorach.lean retains the definitions of the upstream statement and uses only the needed imports. For the source check, download the OEIS b-file https://oeis.org/A035312/b035312.txt as sequence and run python3 verify.py. Run python3 trace.py 1200 for a small exact scan with Python integers.

For the larger computation, compile zorach.cpp with g++ -O3 -std=c++17 and run it with at least 7 GiB free RAM. The table stores every cell index, including all hash collisions. Every match on its 64-bit key is inspected. The run returns 2 if a match needs a large-integer check. The completed result in receiptR exited 0 with no such matches. validate.py checks the source hash, the first 1,800 starts against trace.py and every start in the published table. The finite results are computational evidence, separate from the Lean results.

## Mixed trials

Compile Charge after Window, then Small and Count. The quadratic lower bound in score.note is formalized as theorem quadratic, under the displayed eventual Short hypothesis and tail threshold. Its proof uses distinct starts rather than distinct witnesses. The extra contradiction for lag at most four in four.note is a written argument. Neither restriction on witnesses follows from the unrestricted conjecture.

Compile Pin, Climb, Length, then Cubic for the finite lag-restricted result in cubic.note. Theorem cubic uses the actual maximum start bound as an input. The mixed trial hypotheses still matter.

## Unconditional exclusion

Compile Boxes, Compress, Growth and Escape after Cubic. Theorem escape proves the quantified statement in escape.note. All growth and tail estimates are internal to this proof. An old collision with k=j=1 and lag 5 already lies beyond its scope.

## Proportional distances

Compile Record and Crash after Growth. The theorem in crash.note forces steep drops in two places for any nearby surviving hit of the stated kind. It does not assume a specific behavior of the starts.
