# A055190 and delayed reports

Clock.lean uses the definitions of the A055190 statement with a smaller Mathlib import. Compile with Lean 4.33.1. The .out file shows the axioms. The result is necessary for an omitted positive integer, not a proof of the full conjecture.

Each label v has count C(t,v) at stage t. There are R(t,v) different labels currently having count v. For v first reported at stage b, number the reports of v in time order, splitting ties arbitrarily. If m is permanently missing, the j-th report of v must occur with delay s satisfying s+j=m+1 for some j from 2 through m+1. Indeed s plus the number of reports so far is the new count. At a crossing of m, the first m+1 events include an extra report in the last segment, and its index is forced. If at most two reports occur in the first m stages, the second must be delayed by exactly m−1 (for m>1).

The exploratory count simulation peaks.cpp takes a stage limit, compiled with C++17. lead.out records a run through 4096. Top two counts are before each update, N and individual low label counts after the update. maxdelay records the largest completed wait from a single first report until the next report, excluding the initial seed as a new label. The simulation is separate from the proof.
