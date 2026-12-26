# Unbounded multiplicity in each progression

The proof in powers.note gives a lower bound for P with many square divisors. There is also a different unconditional result in *every* progression of the critical indices j. For each integer k>0 a positive relative density in the progression has at least k distinct witnesses m. This includes progressions on which all gaps up to any given bound fail.

Fix j modulo a stride M. Choose e>v₇(M), g=7^e, and take α=(3+√2)^e scaled by a power of λ so that λ²<α²/g<λ⁴. Equality is impossible by reduction in the two components modulo 7. Use the definitions of y,s,W,m in powers.note, except that r now denotes a representative of s modulo 2g² with |r|<g, if one exists. Whenever it exists, the same strict inequalities apply for x>4g.

Refine the progression to a single class modulo D=lcm(M,6·7^(e−1)). In each of the two components of Z[√2] modulo powers of 7, λ^6=99+70√2 has difference from 1 exactly divisible by 7. The components use the two lifts of ±3 solving T²=2 modulo 7^a, obtained one digit at a time since 2T is a unit. By the binomial theorem, λ^(2Dh)−1 has order of divisibility e+v₇(h) in both components for 0<h<g. But α² is a unit in one component and zero modulo 7^(2e) in the other. Thus s(j+iD) for 0≤i<g are distinct modulo g² and congruent modulo g. They are odd, so fill every lift modulo 2g² of the initial value modulo 2g. That value is a unit modulo 7, hence exactly one lift works. It persists modulo gD, again by the binomial theorem.

Repeat on the successful progression using M←gD and a larger e. After k steps we have a progression of positive density with k different gaps, hence k distinct m once x exceeds the fixed thresholds. This does not imply positivity at every index.

The script powers.py works out the special case M=6, j=0 mod 6 and e=1,2,4,... digit by digit. The columns of classes give k, e, unit exponent, r, j and period. The pattern in these examples led to the direct square-divisor proof.
