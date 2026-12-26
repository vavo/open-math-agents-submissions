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
