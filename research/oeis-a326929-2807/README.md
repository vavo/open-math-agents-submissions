# A326929, partial results

[Original sequence](https://oeis.org/A326929) and [problem](https://lefttosolve.com/p/oeis-a326929). No claim of a full solution or an official checker pass.

Carry.lean checks the digit uniqueness step in Lean 4.33.1. The argument in carry.note uses this to show that all divisor products are carry-free and to exclude every multiple of 8. The application to products and the argument about the divisor sum are on paper.

## Computational evidence

Compile pal.cpp with g++ -O3 -fopenmp -std=c++17. The source hash, timing, and output are in receiptB. The earlier failed job used an unavailable Boost header, see receiptP.

The search uses all odd palindromic primes up to 15 decimal digits, plus those of 17 and 19 digits using only digits at most 4. Only 11 can be a palindromic prime of even length. Primality uses the seven deterministic Miller–Rabin bases for unsigned 64-bit inputs. The program orders primes by largest digit and then by value. It grows products in descending order, tracking their raw coefficients. If any coefficient exceeds 9, no continuation works. Conversely when every coefficient is at most 9, every divisor is palindromic since deleting factors can only lower the coefficients. Repeated prime factors contribute their full geometric sum. For each nonempty odd product it tries multipliers 1, 2 and 4 subject to the same digit condition.

There is no separate bound on product size. For r odd prime factors with repetition, the digit sum is at least 2^r and at most 9(18r+1), hence r ≤ 10 (at 11 the inequality fails and the exponential grows faster thereafter). The 288-digit buffers suffice for all products and divisor sums.

The run checked 5,529,198 products including 5,335,599 integral means. The longest had 51 digits. All hits above 10 belonged to the two expected families. This does not cover arbitrarily large prime factors.

## Prefix exclusion with unbounded prime sizes

Run python3 prefix.py 1000 10 to reproduce prefix10. See prefix.note for the proof. The only flags for a squared prime are 0 (no square), 1, 2, 4, 8 and 16 (all degrees above 10). Each output lists the first empty depth for 0 through 1000 primes of multiplicity one. Degrees beyond 10 have identical low digits and their high correction is included in the tail estimate. Carry.lean does not certify this part.

## Even case

Run python3 twice.py 1000 17 for the final case t=2u, u odd composite. The proof and coverage are in twice.note. The outputs list first empty depths for each choice of repeated blocks and initial factor. Flag 1 has no exceptional leading digit, flag 3 has one nontrivial prime beginning in 3, and flag -3 includes the prime 3 itself. With no repeats, the first column is r=2. Otherwise it is r=0. There were no unresolved states in the tested range. Each coefficient is packed into 16 bits. Products of prior capped prefixes with new single factors have coefficients at most 18·4·4 before the next cap check. The repeated blocks have total digit sum at most 16.

## Three distinct odd primes

Run python3 three.py and python3 shift.py. The two small enumerations are part of the written proof in threefull.note. The first sets aside one subtree with seven consecutive nines. The second uses bounds uniform in the length of that run. The last inequality is handled on paper. This part does not concern odd factors with multiplicity greater than one.

## Odd repeated factors

Double.lean checks the 450-case table for the first two mean digits in the p²q argument. The necessary conditions and the prime power argument are written out in double.note. This leaves the unbounded even case and odd numbers with at least four prime factors counted with multiplicity, taking account of prior work on odd semiprimes. No proof of the exact root is claimed.

## Four through nine odd prime factors

The new bound supersedes the four-factor threshold above. Run python3 four.py for four through nine distinct primes, and python3 blocks.py 4 9 for multiplicities. The logs are four.log and blocks.log. A negative number in a state represents a completed prime, a positive number records the low digits of an unfinished one. Cases requiring a uniform tail argument are treated in four.note and nine.note. The calculations use integer bounds and no primality oracle. Treat these as written computer-assisted results. The exact main theorem remains open for odd inputs with ten or more prime factors and the unbounded even case.

## Arbitrary number of factors

The sparse-factor argument in sparse.note treats a prime P appearing once. Carry.periods and Carry.edges in Sparse.lean check the finite steps, leaving the reduction to those steps on paper. K counts the digits of the divisor sum of the cofactor. This result needs a gap of at least K+8 positions.

A uniform fixed-depth prefix argument faces a separate obstruction. Fix any L. For unbounded r, a decimal shift of 2^(−r) lies strictly between 1 and 1+10^(−L), by irrationality of log10(2) and density of irrational rotation. Assign all r unfinished factors low and high digits 1 followed by sufficiently many zeros. The formal product of the individual averages is 1 modulo 10^L, while its leading L digits can be 1 followed by zeros. These formal prefixes respect the raw coefficient cap. This is an obstruction to a proof using only a uniform number of outer digits. It makes no primality or existence claim. A complete proof still needs to deal with overlapping digit supports and arbitrary r.
