# MO 214358 and earlier visits in bad Laver tables

This is work toward the first question in https://mathoverflow.net/questions/214358. The liminf is unresolved. No complete solution or official verdict is claimed.

Use Lean 4.33.1 with Mathlib. Compile Visit.lean then Orbit.lean. The former takes the definition IsBadLaver directly from the root and uses a smaller import. Both .out files are local axiom reports.

Fix a column value v and consider every row x<v that reaches v. The last such row is v-1. From any earlier row take the entry u immediately preceding a visit to v. It cannot be n because that would send x back to x+1. Thus x<u<v, and u reaches v at column x+1. Choosing the first such visit for each nonroot row gives an increasing parent map to v-1. The proof does not require a unique choice.

The last edge into v-1 comes from some b between x and v-2. Row b visits v-1 and (v-1)*(b+1) = v = (v-1)*1. A row repeating at two positions must reach n at their difference. In fact the row iterates the map t ↦ t*(u+1) starting at n, and every point in that orbit returns to n by strict growth away from n. This proves gate_top, including the exact restriction (v-1)*b = n.

The finite probes build only the increasing section of each row through the first n. The next entry after n is the first one again. Compile traffic.cpp with C++17 and supply the sizes in traffic.txt to collect visit counts. The ratio miss/n counts unused transition slots divided by n, so it can exceed one. Compile adjacent.cpp with OpenMP for odd-size searches for consecutive long periods. The latter checks odd n from 5 through 139999 in blocks of 5000 sizes, stopping after a block with a pair of periods both above 32. Neither probe is an asymptotic bound.

## What fails at size 25971

The OpenMP run completed every odd size from 5 through 29999. See receiptP for the result and input SHA-256. In the 25971 table the periods starting at 23518 are 4,3,132,36,7,5,3,3. Thus bounding the smaller of any adjacent pair by 32 at odd sizes cannot work. A separate Python implementation confirms the pair and gives the full rows in witness.out. Run python3 witness.py in this directory. The period data are computed outside Lean.

Shift.lean proves tail_copy. For an interval of rows [a,n), choose a shift m divisible by one return time of each row strictly between a and n. The rows in the larger table at labels x+m agree with the corresponding old rows after adding m to the output, through column n. The entry at an intermediate row is already known by downward induction. Thus its return time still works there, so one can subtract m from the input column. For a uniform shift without any data, (n-a)! suffices by bounded_hit and copy_factorial. In particular the finite example recurs at arbitrarily large odd sizes. With the numerically calculated periods, a shift of 51860150873397266400 or any multiple works. This transfers a fixed pair. It gives no bound on the density of long rows.

Build.lean imports Orbit and constructs a family for the exact predicate for all positive n, including the singleton table. It fills rows in descending order. During each extension, all iterations stay strictly above the new row, so old values still give the required recurrence after the row is installed. This addresses the existence requirement for a possible disproof. An asymptotic lower bound or vanishing subsequence is still needed.

## Whole columns using a smaller distributive table

Compile Lift, Order, Project and Count in that order, after Shift. The theorem mass in Count.lean is a finite lower bound on the exact numerator. Take a positive divisor d of n admitting a distributive table. Count ordered pairs of labels (x,y) with x<n, no outputs divisible by d in row x except n, and x*y in the last d labels. Each pair supplies all n choices of z.

The key point is that reduction to 1..d preserves the operation and reflects order on the image of such a row x. Project.lean derives the homomorphism from the smaller table's law, including its last column. Before the first visit to n, the labels and their projections must both strictly increase since neither can hit the top of its table early. Every label in the image has such a first visit. When x*y is in the last block but below n, projection of (x*y)*(x*z) is strictly above projection of x*y. Order reflection forces x*(y*z) into the last block too, where projection is injective. When x*y=n, both sides belong to the same row and the row's injectivity under projection suffices.

Run python3 masses.py for masses.out. Columns give m, d, n=md, the number of qualifying rows before the final-product test, the number Q of qualifying pairs, and Q/n². At m=1023,d=256 the sample gives 0.594952, compared with 2/1023 from the terminal rows alone. The Lean bound assumes the smaller table is distributive. The numerical table counts Q and does not prove that assumption. The bound with d=1 is just 1/n for n>1. A uniform positive lower bound for all n remains open.
