# A397740, visibility beyond a fixed trial height

The target is the [partial-sum conjecture](https://oeis.org/A397740) for the [city sequence](https://oeis.org/A400000). Local Lean 4.33.1 results, not a complete proof. Compile Ages.lean then Bound.lean. See shell.note for the dyadic summation on paper.

Skyline.Sees is the source formula using a function of the position, including collinear views. Its hypotheses make no assumptions on generation. Skyline.downward shows that a source i of height U can contribute at most (m+2)U/g times to targets no taller than U, viewed at height x_j−2g, provided the first j positions fit into W or one of the last W heights is at least x_j−g, and W ≤ 2^m. The target height is assumed at least 2g and g is positive.

The downward estimate by itself places no restriction on a low source reaching a much higher target for the first time. Understanding those events is necessary to obtain the constant three.
