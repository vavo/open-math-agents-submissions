# What eventual growth by one would force in A055190

Written argument for the seed 4. Use stage t for the cumulative list through t appended segments. A label with positive count grows by at least one at each update. Consequently, once the maximum count exceeds 4, that maximum is new as a label. Indeed, if it was an earlier count, the earlier reporter now has strictly larger count. The maximum therefore increases strictly and the number of labels increases by at least one.

**Claim.** Suppose the number of labels minus t is bounded. Then the set of all labels is cofinite, all counts tend uniformly to infinity over the current labels, and the number of labels tied at the maximum tends to infinity.

Eventually there is exactly one new label at each stage. On this tail use the number n of distinct labels as the stage index, starting at n₀. Write H(n) for the maximum count. The new label added on passing from n to n+1 is H(n), larger than every existing label. Let v₁,v₂,… list the entire support in increasing order. Thus H(n)=vₙ₊₁. For each label x present at n, its count C(n,x) belongs to this list. Define its lag ℓ(n,x)=n+1−j when C(n,x)=vⱼ. Each lag is nonnegative and nonincreasing because counts strictly increase in rank. Every fixed label has a constant eventual lag d(x), so its count eventually equals H(n−d(x)). In particular the number of reports of x at stage n, meaning sources whose count equals x, eventually equals H(n+1−d(x))−H(n−d(x))−1.

### Case one: every eventual lag has finitely many labels

For fixed k, the set of labels at lag at most k increases by inclusion and is contained in the finite set whose eventual lag is at most k. Thus the number at each fixed lag k stabilizes, say at mₖ. In particular m₀≥1. For each fixed age a≥1, label H(n−a) at stage n has eventual count

    zₐ = a−1 + m₀+…+mₐ₋₁.

In fact it was first reported a stages earlier and at the following stages reports of it come from lags 1,…,a−1. The zₐ are strictly increasing. For any fixed label x, all reporters of x at large stages are among the unique births of ages 1 through x since older counts exceed x. Thus the number of reports of x eventually equals one if x is a zₐ, zero otherwise. In particular z₁ is an actual label and is eventually reported once per stage. The preceding lag formula forces H to increase by two each stage eventually. Hence every label must eventually be reported once per stage, so vₐ=zₐ for every a.

For j≥n₀ the j labels present at stage j all have lag at most j. So m₀+…+mⱼ≥j and H(j)=vⱼ₊₁=zⱼ₊₁≥2j. But in the original time variable t with j labels present, every count is at most 1+t+j. There is at most one initial copy, at most t noun copies, and each of the j sources can report a given value at most once. At t=6 the support is {1,2,3,4,5,6,7,8}. Thereafter it grows by at least one, so t≤j−2. This contradicts H(j)≥2j.

### Case two: infinitely many labels have a common eventual lag k

Fix k+2 such labels, and let B be their largest value. Fix also B+1 labels of eventual lag k. At every sufficiently late stage n+k these latter labels all report H(n), so every sufficiently late birth exceeds count B by age k+1, counting its birth stage as age one. All earlier labels eventually exceed count B too. Only the k youngest labels can then report any of the selected k+2 values. Yet the k+2 selected labels have identical count increments and therefore identical numbers of reports. Those numbers must all be zero. Hence H increases by one at every sufficiently late step.

Consequently all large integers occur, and each fixed label eventually receives zero reports by the lag formula. Given B, only finitely many labels are ≤B, and after some stage none is reported. Every current count is reported, so the minimum count tends to infinity. In particular the count of the newest label tends to infinity. At birth this count is the number of previous maximum ties. This proves the claim.

### Remaining gap

This case leaves possible finite omissions. The argument also leaves open trajectories where the number of labels minus the number of stages grows without bound. The exact support at t=6 follows directly from the OEIS recurrence. No growth estimates have been assumed in either case beyond eventual growth by one.

### A linear supply of peak ties would be necessary

Write h for the finite number of missing positive integers. On the eventual tail H(n)=n+h+1. At stage n let r(n) be the number of labels with maximal count and let d(n,x)=H(n)−C(n,x). For each existing x its deficit drops by exactly the number of reports of x at this step, since the peak and the noun copy both grow by one. Thus leaders persist, and r is nondecreasing. The total list length is n(n−1)+K on this tail, with a constant K, by increments 2n. Hence

    ∑ d(n,x) = (h+2)n−K.

For sufficiently large n set s=r(n). We proved s tends to infinity. All labels ≤s that ever appear are already present at stage s. Each step i from s through n−1 creates H(i) with count r(i). At the next step that label reports r(i)≤s, consuming one unit from the deficit of a stage-s label. Thus

    n−s ≤ (h+2)s−K,    so    (h+3) r(n) ≥ n+K.

In particular the bounded-excess regime would require a positive fraction of the support tied at the maximum at every late stage, not merely unbounded ties.
