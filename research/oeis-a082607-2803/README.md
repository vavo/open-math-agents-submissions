# A082607 • Greedy square-product walk

Local research toward the permutation conjecture in [OEIS A082607](https://oeis.org/A082607). Its indexing starts at 0. The hypothesis Walk in Ray.lean is the upstream predicate IsA082607 with the same initial value and least-choice rule.

Compile Ray.lean and Split.lean before Descent.lean with Lean 4.33.1 and Mathlib. The argument is in descent.note. A rising tail would trap the greedy walk in one family x with c x = r² + 1. The split lemma instead gives a fresh smaller neighbor outside the family. This rules out eventual increase. It leaves open the question of whether every positive modulus admitting a square root of −1 eventually occurs.

Mirror.lean, compiled after Ray.lean, verifies the record recurrence explained in mirror.note. The bound in ratio.note and the propagation argument in holes.note are written arguments only. In particular the estimated omission count concerns permanent omissions. A prefix can still contain many gaps even if the conjecture is true.
