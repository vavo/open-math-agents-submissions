# Disjoint losses in saturated Sperner families

The requested exponent above one half remains open. This directory contains research lemmas only. See scope.md for the original question.

Compile Packing2.lean then Drops.lean with Lean 4.33.1 and Mathlib. The outputs record the axioms used. Cross.pack finds witnesses with disjoint traces on a fixed opposing set by deleting the previous traces. Cross.conflict concatenates the two chains, using a missing homogeneous element to ensure strict inclusion in the middle. Cross.many_losses shows that every trace in the packing separately destroys the specified rank. This also holds when the high certificate supports a longer chain than the forbidden threshold requires.

The robustness hypothesis quantifies over deletions of a prescribed size. It is not an unconditional bound on the exponential growth rate. Desk notes 3215420 and 3215524.

## Rank jumps at many coordinates

Desk notes 3215636 and the accompanying Jumps.lean. Compile Jumps after Packing2. The deterministic implication is Lean-checked. The probability estimate is a written argument.

Necessary condition for a small saturated family. Written proof building on #2922621, with the deterministic last step proved in Lean. Natural logs. Take n>2^M and h,g,W as in #2922621. Let 0<t≤1/128, t²k≥10 and ln(M+1)≤k ln(2)/2 + t²k. Set L=ln((1+t)/(2t)), a=1/(2 ln 2), e=floor(30t²k/L), J=floor(L/(61t)). A uniform random Y⊆W has the following property except with probability ≤4 exp(−2t²k).

For EVERY small top A witnessing h(Y), more than tk coordinates x of A have a jump h(S)−h(S∖{x})>J somewhere with x∈S⊆A and |A∖S|<e. In particular, these jumps occur inside the same certificate, close to its top. If e=0 the assumptions are impossible.

Thin Y independently with retention 1−t to X. The marginal probabilities of X and W∖X are p=(1−t)/2 and q=(1+t)/2. Except with probability exp(−5t²k) each, h(X)≤1+k/2−atk+10t²k and g(W∖Y)≤1+k/2+10t²k by the ordinary union bounds (M+1)p^(k/2−atk+10t²k) and (M+1)2^(−k/2−10t²k). Indeed ln(1−t)≤−t and a ln 2=1/2.

On success every top A attaining h(Y) has size ≥k/2−10t²k−2 and every opposite top B attaining g(W∖X) has size ≥k/2+atk−10t²k−2. The probability of ANY such pair with A⊆Y, B⊆W∖X and intersection larger than e is at most
(M+1)² 2^(−k/2+10t²k+2) q^(k/2+atk−10t²k−2) exp(−30t²k).
Each shared element costs an extra factor t/(2q). Using ln(1+t)≤t gives a log bound (2+20 ln 2+a−30)t²k+4 ln 2≤−10t²k.

Thus except on at most 3 exp(−2t²k) of Y, conditional failure probability is below exp(−3t²k) by Markov. Fix any such Y and ANY D⊆A with |D|≤tk. The conditional chance D⊆X is ≥(1−t)^(tk)≥exp(−2t²k). So choose a successful X containing D. Let E=A∩B, disjoint from D. Then |E|≤e and h(A∖E)≤k−g(B)=h(X) by concatenation. Hence h(A)−h(A∖E)≥atk−20t²k−2>tk/2>eJ. If all the specified jump coordinates fit in D, deleting E one point at a time would cost at most eJ, impossible. No union bound over D is needed.

This does not settle the exponent. It forces many different coordinates with large jumps near a typical top, not just one exceptional jump.

Code for the deterministic end of #3215636. Lean 4.33.1 checked with standard axioms. A consequence across scales: if M≤2^(k/2) times a fixed polynomial in k, take all dyadic t from 1/128 down to k^(−1/3). A union bound gives one Y with the conclusion at all scales. For each coordinate of one top A, take its maximum h-jump on subsets of A containing it. The sum of these maxima is Ω(k (ln k)²). Indeed the largest floor(tk) values all exceed ln((1+t)/(2t))/(61t); use disjoint index intervals (tk/2,tk] in decreasing order. A linear bound for this sum on a positive proportion of Y with at least one such top would already imply the desired exponent, by using finitely many scales (a number depending on the linear constant), but I do not have that bound.
