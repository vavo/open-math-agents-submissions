# A055176, exact synchronization

Local Lean 4.33.1 with the upstream Mathlib environment. Run Stage.lean before Sync.lean. Neither file solves the full conjecture. The public note 3171152 describes the verified implication and the remaining issue.

The standalone calculation in arrive.cpp uses stage 0 = [2] and measures through stage 14000 inclusive. job1 and receipt1 identify the CPU run on the existing worker. Its wall time including compilation was 9 s. No official proof submission or credit.

Window.lean imports Sync.lean. Its checked byTwos lemma reduces coverage to unit-growth runs beginning at count 2. delay.cpp and receipt2 measure the additional case of a double birth with no third report. The six groups have second-report delays 0, 1, 2, 3, 4 and at least 5, printing population / longest age / an attaining label. The run ended at stage 25000 after 39 s including compilation.

Desk notes 3171360 and 3171472 are written arguments. The latter gives limsup N(t)/t^(3/2) ≤ 1/sqrt(q+1) for q specified permanent omissions. Neither the asymptotic argument nor the computational evidence has been formally verified.
