# Two families for A266230

This is partial research on the signed conjecture. With Lean 4.33.1 and Mathlib, compile Quartic, Left, Parameter, Obstruction in that order. The positive ray starts at 33 with step 126. The negative ray starts at -18300 with step -25200. Parameter and Obstruction concern the variable-sum approach of desk note 2919249. They do not constrain arbitrary solutions.

The RunPod job in receiptR screened degree patterns (6,4,3) modulo 65521. It skipped degenerate eliminations and zero slopes. Run exact.py to reconstruct the rational coefficients of the three modular hits. Two differ only by scaling. The affine changes t=(6n+5)/2 with weight 1/3 for the second and t=(3n+4)/2 with weight 2/3 for the first give the Lean formulas. A weight h multiplies x by h³ and y,z by h².

For the separate compatibility check, save the response from https://wiki.lefttosolve.com/api/lemmas/fe96070ee3981bc94614 as prior-fe96070ee3981bc94614 and run overlap.py. Both rays are disjoint from all 350 progressions in that certificate. The comparison uses gcd arithmetic in Python.

## Why degree six adds new cases

Compile Mod, System, Center, Middle, Divide, Shift in order after Quartic. The structure Ray records the seven coefficients of the polynomial identity. Sun.gap proves the mod 9 obstruction at every translate, and Sun.separation excludes both new families from the image of every nonconstant progression identity of degrees at most (3,2,2). See gap.note for the descent.

Descent imports Quartic and proves the independent d⁴ slope constraint. With the earlier wiki data downloaded as above, run fourth.py to check normalization. verify_prior.py checks the old polynomial identities by seven-point interpolation in integer arithmetic, along with the bridge witnesses. This comparison is separate from the Lean theorems.
