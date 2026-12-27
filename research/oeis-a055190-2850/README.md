# A055190 and delayed reports

Clock.lean uses the definitions of the A055190 statement with a smaller Mathlib import. Compile with Lean 4.33.1. The .out file shows the axioms. The result is necessary for an omitted positive integer, not a proof of the full conjecture.

Each label v has count C(t,v) at stage t. There are R(t,v) different labels currently having count v. For v first reported at stage b, number the reports of v in time order, splitting ties arbitrarily. If m is permanently missing, the j-th report of v must occur with delay s satisfying s+j=m+1 for some j from 2 through m+1. Indeed s plus the number of reports so far is the new count. At a crossing of m, the first m+1 events include an extra report in the last segment, and its index is forced. If at most two reports occur in the first m stages, the second must be delayed by exactly m−1 (for m>1).

The exploratory count simulation peaks.cpp takes a stage limit, compiled with C++17. lead.out records a run through 4096. Top two counts are before each update, N and individual low label counts after the update. maxdelay records the largest completed wait from a single first report until the next report, counting the initial seed as already born at time zero. The simulation is separate from the proof.

Shadow.lean imports Clock and proves a test on individual counts at two times. If p first reports a new label v at b and at b+m−1 all counts except those of p and q remain below v, then omission of m>1 forces the count of q at that precise stage to equal v. The budget lemma uses monotonicity and counts each source by a single crossing of v. No ordering over all intermediate steps is assumed.

Compile marks.cpp with C++17 and run with 4096 to obtain recdata. For time T take record labels born at stages T/2 < b+1 ≤ 3T/4. Waiting times are truncated to T+2−(b+1) when no repeat report has arrived by T. The calculation supports further investigation of separation but gives no asymptotic guarantee.

## Sum of the top two count differences

Area.lean imports Shadow. H(t) and S(t) are the largest and second largest counts at stage t+4, allowing ties. Theorem existsPeaks proves existence. A label achieving H(t) reports a new value because all counts grow strictly once positive and the initial seed is 4. If m>1 never occurs, lag proves H(t) ≤ S(t+m−1). Thus gapSum bounds the sum of H−S up to but excluding T by (m−1)H(T) for T≥m−1. Theorem coverage derives the exact target under the remaining hypothesis that for each k some T≥k makes this sum strictly greater than k H(T). It is a conditional result.

area.cpp with argument 8192 gives gap-values.txt. Columns give the original stage, peak, runner-up, cumulative gap since stage 4 excluding the given stage, and the ratio of that sum to the current peak. The values do not prove unbounded growth.

## Rank rigidity

Shift.lean imports Area. In a window from b to b+m−1 suppose p realizes the original peak and only p,q can reach it by the end. Under omission of m, p is the unique leader throughout, with q hitting the old peak exactly on the final stage. Overlapping consecutive windows for the same p,q imply R(b,p)=R(b+m−1,q), where R counts all reports of the label. If a larger window with the same restriction exists, at most one integer from 2 through its length can be missed. No stability hypothesis on the intermediate order of counts is needed.

## Counts one and two

Flow.lean imports Shift. At stage t let D count unseen labels reported exactly twice, and E count labels currently seen exactly once that receive at least one report. There is an exact balance R(t+1,2)+E(t)=R(t,1)+D(t). Summing from zero, for b≥1 the excess of E over D through stage b−1 equals C(b,1)−C(b+1,2). Under omission of m in a two-label window with p=1 and q=2, forcedLedger identifies the excess with the growth in the second label from stage b+1 to b+m−1.

transfers.cpp 8193 gives flow-data.txt with columns b, cumulative D, cumulative E, excess, and the last three quantities over the most recent block only. Both identities are checked during the run. The exceptional case of label 2 being absent at stage 1 is accounted for. No extrapolation from this table is used in the Lean file.
