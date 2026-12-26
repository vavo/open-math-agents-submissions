# Searching for a fifth square-additive row

This is a bounded computation for [MSE 3099983](https://math.stackexchange.com/questions/3099983). No five by five solution was found. The desk notes give the search region and result. No result has been verified in Lean.

The input file grids has four row shifts followed by five column shifts on each line. It is normalized from earlier public tables and the question examples by seeds.py. The search uses the supplied grids directly.

Run python3 pack.py to generate search.cpp, then compile with g++ -O3 -fopenmp -std=c++17 search.cpp. Run the resulting executable and compare records grouped by grid against receiptR. The order of complete groups may vary. validate.py checks the saved receipt and source hash. Run python3 half.py for the sign calculation.

For each good prime, a reduced polynomial pair (u,v) describes a divisor on y²=F(X) where F is the product of X plus the five columns. To add a known point (x,y), cancel its conjugate if present. Otherwise interpolate a polynomial L=v+h u through the point, using a derivative at a repeated point. At degree two, the new pair consists of (F−L²)/(u(X)(X−x)) and the remainder of −L. At smaller degrees one just adjoins the point. Every one-point class, including the identity at infinity, reduces to degree at most one at every good prime. The program uses this as a necessary condition only.

The prior grid sources are listed in the December projective search archive in the local project workspace. No restricted witness region here is equivalent to the full conjecture.

## Shared triples

The search uses the three shifts 2a², 2b², 2c² on both sides. Read sync.note and direct.note for the exact scope. No edge between extra vertices survived in these computations.

Compile rays.cpp with the same flags. Its given receiptS lists the primitive triples. Python 3 runs combo.py using this file, verifying the three required square conditions on every extra vertex. Generate intersect.cpp with mkdirect.py. Compile and run that file the same way to enumerate by root denominator. The saved output receiptT is read by inter.py for exact verification and combination with the earlier search. Both receipts include the source hash and job metadata. The Python scripts check these hashes before using the results.

## Four-column extensions

Run python3 curves.py >curves.txt and compile curves.cpp as curves with C++17 and -O3. Run ./curves <curves.txt >kept then python3 exact.py, python3 join.py and python3 cascade.py. This last step uses both orientations of each 4 × 4 core and all reference columns. See quartic.note and cycle.note. The code tests all signed vectors up to overall sign, including even sums. The monic coordinates for the cubic are (AX,Ay) with A the product of the three column differences. Infinite reductions are retained for subsequent checks. A zero root in the reference column is tested separately. Rational shifts become integral by multiplying all entries by a common square and translating the least row to zero.

The 545 normalized grids contain 3108 oriented 4 × 4 cores counting transposes. All 2664 extensions returned by the last search already occur in these grids. No opposite completions gave a square at the new corner. The bound applies to the specified generators and vector range only.
