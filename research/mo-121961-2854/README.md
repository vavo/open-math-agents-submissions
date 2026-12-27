# MO 121961 and the checksum construction

[Question](https://mathoverflow.net/questions/121961). Work toward the first solve. The exact asymptotic optimum is unresolved.

Compile Checksum, Support, Average, Constraint in that order with Lean 4.33.1. The finite inequality OMA.S_mo_121961.spread uses the original IsCover definition. The concentration and asymptotic deductions below are written arguments.

The suggested permutation approach has an obstruction for the standard checksum construction. The obstruction also applies to arbitrary supplements. Write k=floor(n/2), M=binom(n,k), identify the ground set with a finite abelian group of order n, and fix r. Let H be all k-sets with sum r, U the (k−1)-sets missed by H. For ANY cover C, the number of members OUTSIDE H is at least (1−o(1))M/k, uniformly over relabelings and r. So no asymptotically optimal cover can even contain a positive fraction of its blocks in any one checksum class. In particular the proposed union with a permuted second copy will not work.

Lean 4.33.1 checked the finite calculation Cover.one_step, miss, extra, bound, mass with standard axioms. A is reached iff r−sum A is absent from A. For B of size k, deleting x∈B gives a miss iff δ=r−sum B is nonzero and x+δ∈B. Hence the number u(B) of useful deletions is zero in H, otherwise |B∩(B−δ)|. If outside an exceptional family E every useful count is ≤t, then |U|≤t |C∖H|+k|E|. No uniformity assumptions on C.

Written asymptotic argument: For a uniform k-set B and fixed nonzero δ the overlap has mean k(k−1)/(n−1). A swap changes it by ≤4. The bounded differences inequality for sampling without replacement gives tails exp(−Ω(n^(1/3))) at deviation n^(2/3) (reveal the first k elements of a random permutation, coupling two next choices by transposition). Union over fewer than n shifts. Thus outside |E|=o(M/n), every non-H block has u(B)=k/2+o(k). Distinct H blocks share no deletion, hence |H|≤binom(n,k−1)/k=M/(n−k+1). Double-count useful deletions from all k-sets: (n−k+1)|U|=sum_B u(B)=(1/2+o(1))kM. Thus |U|=(1/2+o(1))M. Substitution proves the bound, and k|H|=binom(n,k−1)−|U| gives |H|=(1/2+o(1))M/k. Starting with H forces at least (3/2−o(1))M/k blocks. This leaves distributed constructions open.

The finite incidence calculation behind #3216676 now checks with the root IsCover definition, Lean 4.33.1 using standard axioms only. Let k=floor(n/2). For any family G of k-sets each with at least l useful deletions, l|G|≤(n−k+1)|U| by injecting (B,x) into (B∖{x},x). With t an upper bound outside E, the combined result for ANY cover C is

l|G| ≤ (n−k+1)(t |C∖H| + k |E|).

Apply the written concentration argument to take |G|=(1−o(1))M and t,l=k/2±o(k). If C lies inside a union of h fixed checksum classes, possibly using different permutations or abelian groups, sum the resulting h bounds on |C∖H_i|. Each member is counted at most h−1 times. Thus |C|≥(h/(h−1)−o(1))M/k for every fixed h≥2. This rules out even selecting arbitrary subfamilies of a bounded number of permuted classes. The asymptotic statement remains a written argument.
