# A402170 additive variant

Partial results, 26 December 2026. The permutation conjecture remains open.

Base.lean has the exact IsSumArray from upstream affe414757611856675af18dbe01a2a427d7cd7f with reduced imports. Compile Base, Arcs and Chains in order with Lean 4.33.1, Mathlib and this directory in LEAN_PATH. Theorem chain_cost gives the moving-threshold bound in desk note 3182092. The applications in the note are on paper. No full official verdict.

array.cpp computes p=S−1 row by row. For each earlier row r, mask[r] stores all earlier p_i−p_r differences, shifted by B. Take the OR of windows starting at B+lo−p_r(k), where lo is the least unused value in row i. The first zero gives p_i(k). The output splits columns 60001 through 120000 by p2(k)>k. Bins are indexed from zero by floor(8*p_i(k)/k). The clear count requires p_r(k)>max_{j<k}(p_r(j)−p_i(j)) for every 2≤r<i. This is finite evidence only. The RunPod job identifier and output are in jobP and receiptP.
