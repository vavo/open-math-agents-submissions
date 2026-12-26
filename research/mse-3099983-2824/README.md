# Searching for a fifth square-additive row

This is a bounded computation for [MSE 3099983](https://math.stackexchange.com/questions/3099983). No five by five solution was found. The two desk notes give the search region and result. Neither result has been verified in Lean.

The input file grids has four row shifts followed by five column shifts on each line. It is normalized from earlier public tables and the question examples by seeds.py. The search uses the supplied grids directly.

Run python3 pack.py to generate search.cpp, then compile with g++ -O3 -fopenmp -std=c++17 search.cpp. Run the resulting executable and compare records grouped by grid against receiptR. The order of complete groups may vary. validate.py checks the saved receipt and source hash. Run python3 half.py for the sign calculation.

For each good prime, a reduced polynomial pair (u,v) describes a divisor on y²=F(X) where F is the product of X plus the five columns. To add a known point (x,y), cancel its conjugate if present. Otherwise interpolate a polynomial L=v+h u through the point, using a derivative at a repeated point. At degree two, the new pair consists of (F−L²)/(u(X)(X−x)) and the remainder of −L. At smaller degrees one just adjoins the point. Every one-point class, including the identity at infinity, reduces to degree at most one at every good prime. The program uses this as a necessary condition only.

The prior grid sources are listed in the December projective search archive in the local project workspace. No restricted witness region here is equivalent to the full conjecture.

## Shared triples

The search uses the three shifts 2a², 2b², 2c² on both sides. Read sync.note and direct.note for the exact scope. No edge between extra vertices survived in these computations.

Compile rays.cpp with the same flags. Its given receiptS lists the primitive triples. Python 3 runs combo.py using this file, verifying the three required square conditions on every extra vertex. Generate intersect.cpp with mkdirect.py. Compile and run that file the same way to enumerate by root denominator. The saved output receiptT is read by inter.py for exact verification and combination with the earlier search. Both receipts include the source hash and job metadata. The Python scripts check these hashes before using the results.
