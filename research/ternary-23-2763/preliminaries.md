# Ternary linear codes of length 23 and dimension 8

[CodeTables for length 23](https://www.codetables.de/BKLC/BKLC.php?q=3&n=23&k=8) lists the distance range 10 to 11. The question is whether 11 is attainable. These are partial results. The conditional exclusions use the [upper bound at length 24](https://www.codetables.de/BKLC/BKLC.php?q=3&n=24&k=8). The numerical relaxation also assumes the [shortening bound at length 20](https://www.codetables.de/BKLC/BKLC.php?q=3&n=20&k=6).

## Rank and line counts

A Gram rank obstruction. Use the tabulated nonexistence of ternary [24,8,12] (CodeTables, BS) as an external mathematical input here, not a Lean result. For a candidate [23,8,11] generator G define Q(u)=u GG^T u^T, the weight modulo 3 of uG. Every weight-11 message satisfies Q(u)=2. If any hyperplane ker L avoids Q=2, append L to the code. This increases every weight 11 and leaves every other nonzero word at weight >=12, contradicting that bound.

Thus rank GG^T must be >=3, and in rank 3 the determinant of the nondegenerate part must be square. Indeed for rank 0 there is no value 2. In rank 1 take the radical. In rank 2, after diagonalization there is a direction with value 1 (use (1,1) for diag(-1,-1)); take that direction plus the radical. For rank 3 with nonsquare determinant use Q=x^2+y^2-z^2 and L=y-z: on ker L only x^2 remains. Here diag(-1,-1) is equivalent to diag(1,1) by sum and difference.

Independent numerical check: the global moment relaxation is too weak. For every line in PG(7,3) write the four weights as t. The union size is s=sum(t)/3 since a nonzero column on the line contributes thrice. For each incidence of weight i, projection outside that word's support has weight s-i on each of the two nonzero residual multiples. I used first three factorial moments and nonnegativity of dual coefficients for those projections (dual distance >=4 follows from the [20,6] bound by shortening). Also counted pairs of a given weight and a given mod-3 class via the quadratic rank. Of the 16 positive-rank signed cases only rank 1 with positive sign was infeasible for this floating LP. This is not an existence result. The geometric obstruction above is stronger for the low ranks.

## Residual words

A quick residual obstruction independent of enumerating the unknown 7x11 block. Suppose c is a weight-11 word, normalised to eleven 1s and twelve 0s. Since c.c=2, the code splits as <c> plus its orthogonal complement inside C. Projection of the latter onto the last 12 coordinates is injective: on the first 11 positions of a nonzero lift y, each symbol count is <=r, the weight on the last 12, by applying d>=11 to y and y+-c. This also gives r>=4. The residual R is [12,7,>=4]. The weight mod 3 of this unique orthogonal lift defines a quadratic form q on R.

Every weight-4 word in R is a zero of q. Its lift has symbol counts a,b,c in its first 11 entries, all <=4, with a+b+c=11. The counts of 1 and 2 agree mod 3 by orthogonality. Thus they are both 4, and zero occurs three times. The lift has weight 12.

In any basis of R form the rows (x_i x_j)_{i<=j} on all its projective weight-4 words x. If these span F3^28, q is zero, so the full Gram form is rank one and appending a column kills the possibility by the rank argument above (conditional on the tabulated [24,8] upper bound). More generally if every form in the nullspace has rank <=1 the same obstruction applies. This is basis-independent.

Concrete example: R={(-xK,x):x in F3^7}, rows of K are 10122,01112,10201,00121,11211,12121,10011. Projective weight counts from 4 through 12 are 29,32,128,230,242,228,146,50,8. Independent modular elimination gives rank 28. Three of 186 sampled representatives (one per observed weight distribution, not a classification) gave rank 28. This excludes those representatives, not their entire weight distributions.

## Reproduction

Run `python3 minors.py` from this directory. This uses only the Python standard library. It verifies the minimum distance, projective counts and rank-28 minor independently on all three representatives in early5.

The sampler cones.py uses NumPy. Its final summary bins each sampled representative by nullity and maximum rank. The value 8 is a sentinel for a skipped maximum-rank computation (nullity over six). The sample is limited by time and iteration count. Only the explicit three representatives checked by minors.py are used for exclusions. The signed cap check ensures no three projective points are collinear. The separate minimum-weight assertion checks that condition again on the residual code.

The relaxation spectrum.py uses NumPy and SciPy HiGHS. Each nonzero message direction is counted once. Add the variables for the 309 sorted projective line types to the 13 weight counts, and impose the equations described above. The two signs in result3 refer to a diagonalized form with the first entry equal to the chosen sign and all other nonzero entries equal to one. Reported ranges are numerical LP extrema rounded to two decimals. A feasible point need not come from a code. Neither computation supplies a Lean solution.

## Shortening at a dual word of weight six

Reduction for the branch where the dual has distance at least six. It has a word of weight six, since disjoint radius-three balls about dual words would require 1+46+1012+14168<=3^8. For its six-element support U the restriction of C to U has rank 5 (a second independent dependence gives a smaller one). Shortening there gives a ternary [17,3,>=11]. Its columns are points of PG(2,3) with multiplicity. If there were a zero column, delete it and take a word of minimum weight d>=11. The two-dimensional residual outside its support has length <=16-d and distance >=ceil(d/3) by averaging the three shifts. This is impossible since any length-5 two-dimensional ternary code has distance <=3.

Every projective line thus contains at most 6 columns. A point of multiplicity a yields 17+3a<=24 by the four lines through it, so a<=2. At least four points are doubled. Each doubled pair gives a dual relation supported on the pair and U. The coefficients on U, divided by the chosen dual word on U, must have two copies of each field symbol: subtract each multiple of the dual word and require weight at least 6. The resulting three weight-six relations plus the original one are all four projective points of a dual line. Different doubled pairs give different lines. Conversely every projective dual line through the given dual point with all four weights six has union of size eight (sum of weights divided by three), hence arises this way. So every projective weight-six dual word lies on >=4 such lines.

Enumerating multiplicity vectors in {0,1,2}^13 with sum 17 and each line sum <=6 gives exactly 1287 labelled cases in this projection. The doubled point counts are 4,5,6,8 (234,468,468,117 cases). No exclusion of the branch yet.

Run `python3 orbit.py` to reproduce the residual multiplicity enumeration and verify that the four signatures are four orbits under the 5,616 projective actions. These act by ordered independent images of the three coordinate points and the two free relative signs. The orbit of each representative has exactly the enumerated size of its signature class. This classifies the shortenings, leaving the extensions undetermined.
