# Delacorte numbers, A261177

Using the grids by contest participants in [@Abomination81's R1](https://github.com/lefttosolve2/open-math-agents/blob/0927eadee18245a971a14cd75e56391d770b1744/reductions/oeis-a261177.R1.lean), no subset of the cell pairs reflected across any single straight line gives a strict improvement, for any side 6 through 13. This is a computational restriction only. It does not settle the full question.

Place the linked file here as oeis-a261177.R1.lean. Run python3 grids.py to reproduce the reference scores. Run python3 axes.py for the complete reflection check. The output records n, a, b, c, number of pairs, number with a nonzero divisor coefficient, initial slack, search nodes and status. Every line of the form ax+by=c arose as a perpendicular bisector of an unordered cell pair. There are 20184 distinct axes across the eight sides. The sum of pair counts is 43764, exactly the sum of binomial(n²,2). All axes returned exact, none reached the node limit. Total 18605 search nodes, maximum 527 on an axis.

## Exact subset bound

On one axis let y=ax+by−c denote the signed normal coordinate of a cell (using x,y on the right to mean grid coordinates). Each flip negates that coordinate and leaves the parallel component unchanged. Multiply the normal contribution by a²+b². For each divisor d the contribution weighted by φ(d) is m times the sum of squares of its labels' normal coordinates minus the squared sum V², with m=floor(n²/d). This follows by expanding pair distances and gcd as a divisor sum. The first part is invariant. Divisor 1 contributes a constant and singletons contribute zero.

A pair flip decreases V by 2t where t is its positive-side coordinate times the difference of the two divisibility indicators. Put h=(a+b)(n−1)/2−c. Minimize the weighted sum of squares of V−mh after the flips plus the individual linear costs −4φ(d)mht per flip, up to constants. This restores a sharp relaxation even when the axis misses the center.

At each node minimize each square separately over the exact set of attainable residual sums, and each unassigned linear cost separately. The sum is a lower bound. Precompute remaining subset sums backwards. At a branch the old minimum of each term is exactly the smaller of the two child minima, so deduct just the differences from the slack. Zero slack rules out strict improvement. No symmetry pruning is needed.

## GPU search

inputJ.cu is the self-contained CUDA permutation search using the same two largest conjectural grids. Each block applies randomized swaps, including near-reflections, with a short exclusion period on moved labels. Its score changes use integer first moments of gcd minus one. Any advertised improvement has to pass a second, full pair-sum calculation. The search is heuristic.

## Simultaneous actions on many orbits

Both C++17 programs take the included grids on stdin, one n followed by n² entries per row, and a search node limit as their first argument. quad.cpp with limit 3000000 rules out improvements obtained by any permutation of each independent set of positions sharing the same pair of absolute centered coordinates, without interchanging the coordinates. Its lower bound minimizes the two coordinates separately over remaining choices for each divisor. See quad.log.

d4.cpp with arguments 1000000 2 instead tests an independent square symmetry in every 8-cell dihedral orbit and any permutation in each smaller orbit. Each can choose its own operation. The solver keeps both coordinates of each divisor sum together. It tabulates the least final squared norm for each partial sum by backwards recursion, then sums the independent minima. Each partial sum uses the two centered coordinates doubled and packed as 2048x+y. Each coordinate has magnitude ≤84·12=1008. The first orbit can put its smallest label at its first cell by global symmetry. See d4b.log. With second argument 1 the search permits arbitrary permutations in every orbit. The initial small node limit did not resolve all those cases.

These are computational exclusions, without a Lean certificate. The two programs do not rule out a change in the radial assignments of the labels.

## Arbitrary permutations within each square-symmetry orbit

order.cpp resolves the larger family on every side from 6 to 13. Keep the unordered pair of absolute centered coordinates of every label fixed, but permute the occupants of each orbit arbitrarily and simultaneously. No strict improvement was possible. Compile with clang++ -O3 -std=c++17 order.cpp -o order and use

    head -7 grids | ./order 10000000 1
    tail -1 grids | ./order 80000000 1 0 14 1 2 6 3 5 4 15 16 17 28 19 29 18 30 31 42 32 45 56 43 44 57

The specific 13 order puts interacting divisor constraints first. The program now sorts choices lexicographically by divisor contributions. Identical vectors can be merged. When a partial contribution exhausts the available slack, the whole block of equal prefixes is skipped. The nonnegative increments are the differences between consecutive exact independent minima. See exact.log for counts. This is stronger than merely applying one of eight symmetries to each orbit. Equal radii can still correspond to different orbits.

## All permutations preserving each label's radius

On sides 6 through 13 no strictly better grid exists in this family. The only squared radii shared by distinct symmetry orbits in doubled centered coordinates are 50 on sides 8, 10 and 12, 100 on 11 and 13, and 130 on 12. The largest such circle has 16 cells. On each shared circle rings.cpp splits its labels into individual variables. All locations in that circle are allowed, with occupied cells excluded in the recursion. The independent lower bound allows repeated cells for unassigned labels, which only weakens it. The other circles follow order.cpp unchanged. The first variable is always a full orbit or an unrestricted individual label.

Compile rings.cpp as C++17 with -O3 to rings, then use bash runrings.sh. See radial.log. The results for 6, 7 and 9 come directly from the earlier orbit run since no two orbits share a radius. The last column must read exact. A row of search statistics precedes each result. Branch counts depend on ordering. The saved searches total 18229810 nodes. These integer branch-and-bound results do not constitute a kernel proof.

## Neighboring radii

inputR.cpp is the standalone search for a selected pair of consecutive squared radii, indexed 0 through 111. It includes the grids, orders and task list. Build with g++ -O3 -std=c++17 inputR.cpp -o calc and run ./calc INDEX. All labels in those two rings can trade cells freely. Each other label keeps its radius with arbitrary simultaneous exchanges allowed there.

For each label define W as the sum of φ(d) floor(n²/d) over d dividing the label with 2 ≤ d ≤ n²/2. A change in the radial part of the loss for a placement from squared radius r to s is (W−p)(r−s), where the common price p cancels over a permutation. Choose p between the two sorted weights straddling the number of outer cells. Minimize each such unary cost separately in the relaxation and charge the difference on assigning the label. The exact centroid bound and disjointness constraints are otherwise unchanged. A search ending with open or a timeout makes no exclusion.

The adj-exact file lists 59 of the 112 neighboring-radius cases excluded. Each row gives the two doubled-coordinate squared radii, side, initial slack, node count, and status. The other 53 remain open in this search. The initial run had 58 exclusions, 52 node cutoffs and two missing task outputs. The 10×10 case (106,130) was recovered by using order 0 11 1 8 91 7 19 80 10 89 2 79 98 97 92 20 29 70 on the case 74 input. The other retry reached its local cutoff.

## Every single exchange improving the radial term

For each side 6 through 13, choose any two labels at radii r and s with r>s and W_r<W_s using the weights above. Swap their assigned radii. Allow arbitrary permutations of each resulting circle, simultaneously on all circles, including the two affected ones. None of these choices leads to a strict improvement. This is an integer computation. It excludes neither a single exchange sacrificing radial score for better centroids nor a more general reallocation. There are 379 such exchanges, respectively 3, 14, 14, 55, 29, 72, 68 and 124.

Use python3 exchanges.py N with the R1 file present and pipe to a C++17 build of invert.cpp with arguments LIMIT 1 followed by the ordering from runrings.sh for side N. The solver updates the slack by four times the change in score of the starting grid under the exchange, so the threshold stays at the original contest score. The output solved-radii lists the two original zero-based positions, side, initial slack, node count and status. The pod tasks for sides 11 to 13 are also provided as standalone inputI.cpp with indices 0 through 263. The first pod run had 260 exclusions, one node cutoff and three missing worker outputs. All four completed locally with alternative orders. For the local retries use the following overrides.

* Side 10, positions 51 and 76, use order 0 11 1 2 3 4 12 13 33.
* Side 12, positions 26 and 49, move 3 before 26 and 16 before 17 in the supplied order.
* Side 13, positions 116 and 91 or 116 and 77, replace 6 3 5 4 by 3 4 6 5.
* Side 13, positions 90 and 146, replace 6 3 5 4 by 3 5 6 4.

A limit of 90000000 covers the recorded node counts under these orders. All 379 distinct output position pairs were reconciled to the input lists. No complete Lean theorem or official proof submission is claimed.
