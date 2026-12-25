# A214788, the mixed multiplier-two case

Work in progress on the last hypothesis of @jh005479-sudo’s R2. This is a research branch. No claim of a solution to the full question.

In the residual nonsplit-small, split-large case of the desk reflection argument, set A=(p+1)p^(e-1), Q=(q-1)q^(f-1)=2B, L=AQ, J=2p^e q^f-4. For gcd(A,B)=1, A even and J=L=1 mod 3 with L<J, the reflected coordinate can be written as j=J-L+tQ, 0≤t<A. Failure of both j and j-L forces 3|t and J+tQ≤2L. When e=1 this forces t=0, so the endpoint is fixed by reflection. Its norm implies p|129, hence p=43. Gap, Fold and First prove this under the explicit period and residue hypotheses in First.smallBase (namespace Gap). Eval proves the two required prime-square exclusions. Compile in that order with Lean 4.33.1, Mathlib and the current directory on LEAN_PATH. The .out files record the kernel axiom reports.

Numerical evidence only, in lifts.cpp. For a repeated prime r≠43 in this case, put u=ω^(J+4), ω²=ω+1. Then s=u+u⁻¹=(-75+7x)/2, x²=129, from F_J=-5 and norm 1. A split q requires u^(q-1)=1 modulo q² and a nonsplit p requires u^(p+1)=1 modulo p². In either case U_N(s)=0 mod r² for U_0=0, U_1=1, U_{i+2}=s U_{i+1}-U_i and N=r±1, since s²-4 is a unit for these primes. At 43 the discriminant 129 cannot be square modulo 43².

Compute U_N in (Z/r²)[x]/(x²-129). Both roots vanish modulo r by the local Frobenius type, so divide both coefficients by r and test their norm modulo r. A zero norm is necessary. No candidates below 10^9 in this residual class. See receipt1 for the bounds, input hash and counts.

Single.lean now completes the single-power case under those assumptions. Gap.earlier takes q^(f+1), f>0, and q=11 mod 12, along with local periods, coprimality and the residue hypotheses. When p=43, reduce the endpoint to 82 modulo q-1. Among prime factors of F_82+5 only 179 and 892559 are 11 mod 12. At each, the exponent reduces to 86q-4 modulo q(q-1), where the prime-square hit fails. This last computation uses kernel reduction, not native evaluation.

Double.lean and Class.lean address repeated primes. With P=p^(e−1), k=(p+1)/2, any obstruction satisfies t<2P and tB=kP+4 mod 2P. This leaves just one t by coprimality. For q=-1 mod P and f even, B=1 mod P, forcing t=4 or P+4, neither divisible by 3 since P=1 mod 3. See earlierRepeated for the full conditional statement.

compatible.cpp and receipt2 check small exponents in a restricted range. The independent compatible.py varies exponents, producing the example in compatible.out. At (p,q,e,f)=(97,191,26,8764) both first-power congruences, exact prime periods and the full CRT gap are compatible. The remainders of F_J+5 mod p² and q² are 8342 and 33807. This is a limitation on arguments that retain only the prime-level endpoint hits.
