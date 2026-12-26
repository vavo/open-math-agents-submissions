# A402170 additive variant

Partial results, 26 December 2026. The permutation conjecture remains open.

Base.lean has the exact IsSumArray from upstream affe414757611856675af18dbe01a2a427d7cd7f with reduced imports. Compile Base, Arcs and Chains in order with Lean 4.33.1, Mathlib and this directory in LEAN_PATH. Theorem chain_cost gives the moving-threshold bound in desk note 3182092. The applications in the note are on paper. No full official verdict.

array.cpp computes p=S−1 row by row. For each earlier row r, mask[r] stores all earlier p_i−p_r differences, shifted by B. Take the OR of windows starting at B+lo−p_r(k), where lo is the least unused value in row i. The first zero gives p_i(k). The output splits columns 60001 through 120000 by p2(k)>k. Bins are indexed from zero by floor(8*p_i(k)/k). The clear count requires p_r(k)>max_{j<k}(p_r(j)−p_i(j)) for every 2≤r<i. This is finite evidence only. The RunPod job identifier and output are in jobP and receiptP.

Windows.lean imports Chains and proves the aggregate drop bound in windows.note (desk 3182376). The counting of runs with different colors is on paper. The paths in these two lemmas have strictly positive drops.

depth.cpp explores a separate graph on columns 1 to 50000 for normalized shifts m=1 to 32, p=S−1. It tests 2≤i<n, j<k, p_i(j)−p_n(j)=p_i(k)−m>0. It allows donors with p_n(j)≤m and removes targets with p_i(k)≤m in color i. The reached counts are the largest number of distinct endpoints over the shifts for lengths 1 through 5, and the two path counts are maxima of totals including multiplicity. Maxima need not come from the same shift. jobD and receiptD record this separate RunPod computation.

switch.cpp examines shifts that are actually missing in the prefix. Only a unique blocker with positive drop is kept at each end of a switch. For a unique inversion witness the key is 100 times the indicator of q=r plus 0, 10, or 20 for t<l, t=l, or t>l respectively, plus the indicator of p_i(t)>p_i(k). See jobS and receiptS. The separate scalar computation verify.py checks the four examples in finish.note. Output in verified.
