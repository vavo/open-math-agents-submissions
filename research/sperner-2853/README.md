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

## Conditional obstruction

The next argument concerns the limits of the method. The two local moves for the maximum of ranks are Lean-checked in Attach.lean. The rest is written mathematics.

Obstruction to a general upper bound for #3215676. Given any sequence of saturated families of size ≤2^(k/2+o(k)) on arbitrarily large ground sets, one can build others with parameter k' between k and k+2 and the SAME upper exponent for which almost every Y has quadratic jump sum on EVERY top attaining h(Y). This is conditional and does not construct the initial small families. Here is the argument, with just the two local moves Lean-checked.

Use the notation h,g of #2922621 and K=h(W)−h(∅), H=h−h(∅): each of h(∅),g(∅) is 0 or 1, so k−2≤K≤k. Either normalized rank admits removal of one point at a cost ≤1 when positive: use a witness chain, removing a point outside the penultimate member. Thus H also admits adding a point at cost ≤1 below K.

Conversely given any monotone rank on W with these endpoints and both move properties, take ∅ and all minimal sets reaching each level 1,...,K. Take also the complements in the full ground set of the analogous sets for the dual rank. Adjoin a homogeneous block of any size ≥2. Each minimal set at level i has value exactly i, with a predecessor at i−1 by the removal property. Thus the longest small chain inside S has length H(S)+1. The dual length in W∖S is K−H(S)+1. Their sum gives the maximum chain by splitting at the last small member. Inserting any missing set with trace S between the two chains proves saturation for k'=K+2. In the original seed each minimal positive level set belongs to its family by the definition of rank.

Attach fresh coordinates Z and take H'(S,T)=max(H(S),p(T)) for T⊆Z, where p is monotone with p(∅)=0 and has the removal property. Removal follows on either active side, addition on W (Lean Cross.attach_down, attach_up). Cap p at m=K/2+o(K) just above the typical seed rank, chosen so Pr[H(S)≥m]=o(1) by M·2^(−m).

Take b=floor(K^(1/5)), m rounded up to a multiple of b. In each of m/b blocks of b³ points choose C=ceil(2^(b+b^(3/4))) ordered b-subsets. A word concatenates one choice per block. Let p be the longest contained prefix of any word. It admits removal by preserving a prefix one shorter. A uniform T contains a full word with probability 1−o(1) for some fixed choices. Indeed with high probability every block has ≥b³/2−b^(5/2) elements (Chernoff). Conditional on these sets a random b-subset fits with probability ≥2^(−b)exp(−O(√b)), so independent choices suffice by a union bound and averaging.

The small minimal sets are from the seed or word prefixes, at most M+m C^(m/b). Each maximal failure of H'≥i pairs a maximal seed failure with a maximal failure of p≥i. The latter is full outside one block since the prefix requirements are independent, giving at most 1+m·2^(b³) choices per level. Total size ≤2^(k/2+o(k)). Typically every minimal top at level m is a full word. Deleting any of its b points in block j drops rank by at least m−jb+1, since that block can no longer be completed. Summing gives Ω(k²). So small size would not by itself exclude huge jumps on typical minimal tops.
