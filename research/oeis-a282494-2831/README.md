# Necessary ratios for A282494

Let y = at, z = bt with a,b coprime. For every i ≥ 0, the least possible a²+b² in a representation of 27228 · 16ⁱ is **1954**. The ratio 27:35 attains the bound. These are partial results for [Sun’s conjecture](https://oeis.org/A282494).

* Tight.lean proves the base case by exhaustive kernel reduction using integer square roots.
* Scale.lean proves the descent and the bound for all i. The theorems are Slopes.ratio_bound and Slopes.attainable.
* local.note is a written argument about solutions modulo arbitrary integers.
* slopes.cpp searches for actual representations below 2²⁸. pod-result omits the 10,000 count lines that were compared against [the published table](https://oeis.org/A282494/b282494.txt). Rows R give the norm bound, number of primitive ratios, count of uncovered integers, count excluding multiples of 16, first and last such gap and totals by residue class modulo 16. M lists those gaps when their number is small.

With Lean 4.33.1 and the project Mathlib on LEAN_PATH, add the current directory to LEAN_PATH and run

    lean -o Tight.olean Tight.lean && lean Scale.lean

The finite check is separate from the upstream checker. No full proof is claimed.
