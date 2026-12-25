# MO 462058

Research on the single-device problem, with the definitions of neighbors and walkSums from the upstream statement by @Brean0. The Lean module uses selective imports and checks the exponential weight recurrence and reflected pair domination. The conjecture remains open.

DONE: Computational first-moment reconstruction to radius 219, allowing arbitrary infinite binary colorings. No empty-interior or sparsity restriction. This is partial and not Lean checked. Assume equality of just the totals of the readings at all even lengths through 440. Then for every x+y<=219 the unordered pair of colors at (x,y),(y,x) agrees. This does not determine orientations.

Proof of test. Radius zero is immediate. At a first differing folded shell r let d_i be the difference of numbers of marks on orbit (i,r-i), i<=r/2, so absolute value at most two, or one on the diagonal. A vertex visited at a given cut contributes once per choice of two paths from the origin to it of lengths given by the cut and the remainder, reversing the second. Smaller radii cancel independently of orientation. Hence at length 2r the necessary equation is sum d_i C(r,i)^2=0. At 2r+2 the next shell must have a bounded signed sum of its squared binomials equal to
-2 sum d_i C(r,i) [(r+2)C(r+2,i+1)-C(r+2,i+2)-C(r+2,i)].
The bracket counts paths with one backstep, by reflection in the two forbidden lines, also cross-checked by ordinary walk DP.

Exact enumeration: up to sign the only nonzero possibilities in 1..219 for the first equation were r=14 with d[4..6]=(1,2,-1), r=33 with d[12..15]=(2,-2,-1,1), r=62 with d[26..28]=(1,1,-1) or double. None extended. For either equation, start with residual minus target. After indices 0..b-1 require divisibility by gcd of squared binomials over b..floor(r/2). Process blocks between successive gcd increases by splitting the block and joining complementary residues modulo the new gcd, keeping all exact sums and choices. At the final index check the quotient. Rechecked the four extension failures separately by descending magnitude and pruning only when the absolute residual exceeds the sum of the remaining bounds. Radius 220 hit a state cap and is excluded from the result.
DONE: Lean 4.33.1 checked ordered_recovery with the exact neighbors and walkSums and only propext, Classical.choice, Quot.sound. Suppose f and g have the same unordered reflected pair at each vertex, and f(x,y) ≥ f(y,x) whenever x≥y. Neither support has to be finite. If all observed histograms agree then f=g or f is the global reflection of g.

Use mass at a vertex = sum of 2^reading over its length-n paths back to the corner. The next mass equals the sum over neighbors times 2 on red and 1 otherwise. At x≥y write a,b for the f masses there and at its reflection, c,d for the corresponding g masses. Inductively a≥c,d and a+b≥c+d. Inside the wedge add inequalities at neighbors, then use the sorted assignment of 2 and 1. On the diagonal use the sum inequality since reflected neighbors occur together. At the corner equality holds for all n, odd paths being impossible. Equality in the sum propagates to all neighbors by nonnegativity, hence everywhere. If any unequal pair is oriented identically, equality after multiplication by 2 and 1 there forces a=c at all lengths. This equality propagates to the entire connected strict wedge since the multiplier for f there is always ≥ that for g. Positivity of the mass at length x+y now forces equality of the multipliers throughout that wedge. If there is no such pair all unequal pairs are reversed.

This leaves mixed orientations and first differing unordered pairs beyond radius 219. Partial research only.
DONE: Mixed orientation test, by exact calculation. Suppose f and g have equal folded pairs, and among unequal-color pairs the only one oriented the SAME way in f and g is (1,0)/(0,1). All others may have arbitrary signs but switch on passing from f to g. Then no other unequal-color pair is within radius 474 if the histograms agree. The same holds with "same" and "switch" interchanged by globally reflecting g. Symmetric background colors can be arbitrary, including infinite support.

Proof. Write G_uv for the ordinary path count series with weight z per step, o the corner, p=(1,0), and R reflection. Take second moments. The same-time terms are the equal first moments. For distinct sites u,v, summing over weakly ordered visits gives G_ou G_uv G_vo. Symmetric parts cancel by reflection. The contribution from two switching pairs also cancels, so up to a nonzero constant and the common factor G_op the discrepancy reduces to
sum_{x>y} b_q G_oq (G_pq-G_(Rp)q), q=(x,y), b_q=f(q)-f(Rq), q≠p.
Here all series coefficients are finite sums. If r is the first radius with b nonzero outside p, the coefficient at 2r-1 gives a signed zero sum over 0<=i<r/2 with weights
C(r,i) (C(r-1,i)-C(r-1,i-1)) = C(r-1,i)^2-C(r-1,i-1)^2.
Use the suffix gcd sieve of #3139341 with digits -1,0,1. For r=2..474 the only nonzero solution up to sign occurs at 63. It has b=1 at i=0..26, b=-1 at 28, zero otherwise. At 2r+1 its contribution is 577737784886723406442801813962717810 and no signed sum of the radius 64 weights cancels it. Checked the exceptional coefficient separately by direct forward DP from o and from the signed source p-Rp, and infeasibility by descending absolute bounds. This is a computer-assisted result, not a Lean theorem.
DONE: New axis obstruction. Suppose f,g already have equal unordered reflected pairs and every unequal-color pair lies on the axes. Normalize by reflection to match the first unequal pair. Then the FIRST FOUR unequal pairs must all match, regardless of spacing, with arbitrary symmetric background and arbitrary tails. More generally, the first flipped pair must be preceded by an even number ≥4 of matching unequal pairs, equally split between orientations. Paper proof with Lean-checked algebraic obstruction and a finite calculation.

Notation as #3139570. On positive axis indices, let A_i be ±1 according to the orientation in f of unflipped unequal pairs, zero elsewhere, and B_i similarly for flipped pairs. By reflection cancellation in the second moment,
sum A_i B_j W_ij=0, W_ij=G_oi G_oj (G_ij-G_i,Rj),
where indices refer to (i,0). For i<j the initial term is z^(2j) with coefficient 1. Thus at the first flip r, sum_{i<r} A_i=0. Suppose just two earlier unequal pairs p<q. Independently normalize signs to A_p=B_r=1, A_q=-1. Write a,b=A_{r+1},B_{r+1} and c,d analogously at r+2. All lie in {-1,0,1} with ab=cd=0. Write T and U for coefficients of W at offsets +2,+4. The next two equations are
T(p,r)-T(q,r)+a=0,
U(p,r)-U(q,r)+a T(r,r+1)+b (T(p,r+1)-T(q,r+1))+c(1+b)+d a=0.

Reflection in both forbidden lines gives
2T(i,r)=h(i)+h(r)+k(r-i)-2(r+1)[i=1], h(x)=(x+1)(x+4), k(x)=(x+2)(x+3).
For i>=2,
12U(i,r)=m(i)+m(r)+l(r-i)+3h(i)k(r-i)+3h(r)(h(i)+k(r-i))-6(r+2)(r+1)[i=2],
l(x)=3(x+4)^2(x+3)^2-2(x+4)^2(x+3)(x+2), m(x)=l(x)-12(x+4)^2+6(x+4)(x+3).
Indeed from o to i the normalized coefficients are 1,h(i)/2,m(i)/12. From i to r in the wedge, the first two corrections begin with the half-plane counts k(r-i)/2 and l(r-i)/12, subtracting the reflected path to (0,r), first reachable at offset 2i. The opposite boundary x=-1 first affects the straight term at offset 2i+2.

For r≥11 and p=1 the first equation requires (q-2)(r-q-2)=4-a, impossible. For p≥2 it requires (q-p)(r-p-q)=-a. Thus p+q=r or q=p+1 and r=p+q±1. Lean checked that none satisfies the two equations (no_cancel, first_axis, standard axioms). For r=3..10, testaxis.py checks the two equations directly via the four-image formula for each G, also confirming the above expressions through 50. The next case with four earlier asymmetric pairs remains open.
