# A397740, visibility beyond a fixed trial height

The target is the [partial-sum conjecture](https://oeis.org/A397740) for the [city sequence](https://oeis.org/A400000). Local Lean 4.33.1 results, not a complete proof. Compile Ages.lean then Bound.lean. See shell.note for the dyadic summation on paper.

Skyline.Sees is the source formula using a function of the position, including collinear views. Its hypotheses make no assumptions on generation. Skyline.downward shows that a source i of height U can contribute at most (m+2)U/g times to targets no taller than U, viewed at height x_j−2g, provided the first j positions fit into W or one of the last W heights is at least x_j−g, and W ≤ 2^m. The target height is assumed at least 2g and g is positive.

The downward estimate by itself places no restriction on a low source reaching a much higher target for the first time. Understanding those events is necessary to obtain the constant three.

## Close pairs of tall buildings

After Bound.lean compile Pairs.lean then City.lean. City.lean uses the definitions unchanged from upstream main 78ecc2523ae50b358685d9c3d7edf7d8249f9804 in statements/oeis-a397740.lean. The theorem crowded_prefix is specific to that recurrence, with no postulated dynamics or growth hypotheses.

For g > 0 with g ≤ 2^m, count indices j below N with height at least 4g and at least one other height at least 4g among the previous g sites. Their count times g² is at most (m+2)a(N). For each such target there are more than 2g views at trial 2g, of which at most g are near. To estimate the remaining views from i, cap all other buildings at 4g, leaving i unchanged. This preserves each selected view at trial 2g and supplies the recent high site for Skyline.downward. Sum over sources. The final bound has the actual prefix sum on its right hand side, so does not by itself bound the mean.

The outputs contain the axiom checks. No official project check was run on partial results.
