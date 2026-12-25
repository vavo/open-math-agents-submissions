# A computational determination of the optimal ternary linear [23,8] distance

**Result of this computation** — the maximum minimum distance is **10**. We give a generator at distance 10 and an exhaustive nonexistence argument for distance at least 11. This is a computer-assisted argument over finite sets. It has not been certified by Lean or reviewed by the upstream checker.

The [CodeTables entry](https://www.codetables.de/BKLC/BKLC.php?q=3&n=23&k=8) lists the range 10 through 11. For the lower bound, `lower.py` shortens the cited Bierbrauer–Edel generator on its final two positions. The 6,561 messages produce exactly one zero and 108 words of weight 10, with no other word below weight 11. The generator rows after shortening are

```
01100000000110012211112
00010000001111121000011
10001000000002101221120
11000100001010100101111
20000010000212020220111
21000001002202001200210
01000000100011221110120
10000000010122201011001
```

The upper bound below does not require an external table bound, sampling or a floating-point solver. Earlier exploratory notes are in [preliminaries.md](preliminaries.md).

## Reduction to a single relation

Write [n,k] for a k-dimensional subspace of the n-dimensional ternary vector space. All codes in the argument below must have distance at least 11 unless a different bound is specified. For a code D write w(x+D) for the minimum Hamming weight of a vector in the coset.

Suppose C is a [23,8] code. Its dual has dimension 15. If the dual distance were at least 7, disjoint balls of radius 3 would require

```
1 + 46 + 4 binom(23,2) + 8 binom(23,3) = 15227 <= 3^8 = 6561.
```

Let U be the support of a minimum dual word and t its size, so t is at most 6. By coordinate rescaling we can assume all its nonzero symbols are 1. The image of C on these t coordinates is the entire sum-zero hyperplane. Indeed a second independent relation on U could be combined with the first to cancel a coordinate, contradicting minimality. The kernel, punctured on U, is a [23-t,9-t] code D.

For each i from 1 to t-1, lift the vector e_i - e_t of that hyperplane to a codeword, and call the coset of its outside part a_i. A lift exists with the desired distance precisely when for every nonzero vector m of t-1 ternary coefficients,

```
w(sum_i m_i a_i) >= 11 - wt(m) - [sum_i m_i != 0].                 (1)
```

Here the left side is the minimum weight of the resulting coset of D. Necessity follows by adding every word of D. Conversely, the lifts together with D generate the whole candidate, and (1) tests all words outside D. In particular the a_i have weight at least 9, each difference has weight at least 9, and each pair sum has weight at least 8.

## Four small base codes

All the D above have length minus dimension 14. By shortening on independent generator columns we can always reach length 17 and dimension 3. Each shortening deletes one coordinate from words zero there and decreases the dimension by one. The distance cannot decrease.

A [17,3] code cannot have a zero column. Otherwise there would be a [16,3] code. For a minimum word of weight d at least 11, projection onto its complement gives a two-dimensional code of distance at least ceil(d/3). To see this, average the weights of the three translates of a word independent of the minimum word. The d coordinates contribute 2d/3 on average, so the weight outside them must be at least d/3. This proves the kernel has dimension one as well. The resulting length is at most five, but the four projective messages of a two-dimensional code contribute at most 15 in total weight, short of 16.

Consequently the columns up to rescaling are points of PG(2,3), with multiplicities. Every line contains at most 6 columns since its complement supports a nonzero codeword. Conversely that condition suffices. The four lines through a point of multiplicity b count 17+3b columns with repetition, so b is at most 2.

`griesmer.py` enumerates these multiplicities with sum 17 and all 13 line inequalities. `orbit.py` acts by every invertible three-by-three matrix up to scalar. Each orbit fills the complete class of its multiplicity and line-count signature. The last two columns in the table count extensions before applying base-code automorphisms, with signs removed and pairs unordered.

| Base | Doubled points | Labelled patterns | Cosets of weight 10 | Singles | Pairs |
|---|---:|---:|---:|---:|---:|
| 0 | 4 | 234 | 0 | 0 | 0 |
| 1 | 5 | 468 | 2,304 | 1,152 | 6,336 |
| 2 | 6 | 468 | 2,304 | 1,152 | 6,336 |
| 3 | 8 | 117 | 6,144 | 3,072 | 16,896 |

## Lengthening and eliminating small supports

In each base choose three independent coordinates. Every coset has a unique representative zero on them. We use the other 14 coordinates as a base-three index. There are 4,782,969 cosets. The largest minimum coset weight is 9 in the first case and 10 in the others.

To reach [18,4] from [17,3], add one independent position. Its unit vector must lift to an outside coset of weight at least 10. For [19,5], lift two independent positions. Both cosets must have weight at least 10 and both their sum and difference must have weight at least 9. This checks every nonzero combination on two ternary positions. Conversely all such extensions preserve the distance. Signs and the ordering of these positions are immaterial.

`extensions.cpp` identifies configurations related by signed coordinate permutations preserving the length-17 code. Swaps of equal columns and projective transformations preserving multiplicities give a cover by 9 singles and 40 pairs. We do not claim these are inequivalent after lengthening. The second implementation explicitly expands these representatives and checks coverage of every admissible single and pair.

All 40 resulting [19,5] codes have covering radius 9 (`maxradius.cpp`). Thus there is no [20,6] code, since shortening one nonzero position would have to give a [19,5] with a coset of weight at least 10. This rules out t at most 3, by further independent shortenings if needed.

## Exhausting the remaining extensions

For t equal to 4, 5 and 6 we use the 40 pairs, 9 singles and 4 base codes respectively as D. The enumeration appends cosets one at a time, checking (1) on the new combinations. Each combination only needs one of its two nonzero scalar multiples. No independence assumption on the outside representatives is required.

For t=4 and 5 the first search orders the chosen indices and, using simultaneous negation, takes the smallest member of the set of both signs as the first entry. The second search uses every possible first entry in increasing tuples. For t=4 even the two-entry requirements fail. For t=5 triples survive but no quadruple does.

For t=6 regard 0 and the five a_i as six labelled points. A permutation of U relabels these points and subtracts the new last point from all of them. This follows by changing the basis e_i - e_t. Thus any of the 15 differences can become the first entry. Give each difference an invariant label, the representative of its orbit under sign and the automorphisms used. Choose an edge with maximal label, permute it into the first and last positions, and apply an isometry to send the difference to its orbit representative. Every other difference still has label at most the chosen one. The remaining four entries can be ordered. This accounts for every possible solution.

| Base | Oriented cosets of weight at least 9 | First-entry orbits | Four-entry survivors in first search | Five-entry solutions |
|---|---:|---:|---:|---:|
| 0 | 193,440 | 403 | 0 | 0 |
| 1 | 228,552 | 593 | 10,488 | 0 |
| 2 | 268,776 | 361 | 1,444 | 0 |
| 3 | 325,254 | 56 | 1,856 | 0 |

The first program rejects every remaining fifth candidate even before the final five-term check. The independent implementation has different intermediate counts because it uses different orbit labels. It also finds no solution. This exhausts t and gives the upper bound.

## Reproducing the result

Run `bash replay.sh` here with Python 3.10+ and a C++17 compiler with OpenMP. On a Mac with Apple Clang use `SERIAL=1 CXX=clang++ bash replay.sh`. Keep assertions enabled. No third-party Python packages are required for the proof. The script creates a fresh temporary build directory and prints its location.

* The first enumeration uses ternary addition tables and successive min-distance updates. Choosing a new coordinate with coset h updates w(x) to the minimum of w(x), 1+w(x+h) and 1+w(x-h). In-place updates are valid since each three-point line is a clique of unit cost. Files `pack.py` and `pack6.py` assemble the workers from the sources in this directory.
* The second enumeration, `audit.cc` assembled by `packaudit.py`, computes the distances to all 27 base words directly with bit masks. It uses separately produced isometries checked on the row space by `maps.py`, traverses orbits in reverse index order, and generates the coefficient tests of (1) in a generic loop. Both implementations share the four input codes. The second checks the first program's proposed lengthening representatives against its own enumeration.
* The archived worker receipts are `e6`, `e7`, `e8b` and `early9`, including exit codes and SHA-256 hashes of the assembled sources. In the build directory, after running the packers, the receipts can also be checked with `checklogs.py` by supplying these files and removing the four .out files. The script checks counts and termination. Mathematical correctness depends on the reductions and enumerators above.

This result addresses `optimal-minimum-distance-nonbinary-linear-codes` at Left to Solve. No C++ result is used as a Lean axiom.

## Lean verification boundary

[Ternary23.lean](Ternary23.lean) proves the reduction from the original submodule hypotheses to the lift inequalities, using Lean 4.33.1 and Mathlib. The proof uses a collision among 14,168 signed triples in a space of 6,561 syndromes. It takes a smallest non-surjective coordinate projection and proves the ranks of its range H and kernel. It proves that H contains no coordinate unit, so the hyperplane has a full-support normal. It then separates outside coordinates and constructs a linear lift using a right inverse. The last theorem, `Ternary23.toLift`, applies the weight bound to every translate by the shortened code.

The file [Axioms.lean](Axioms.lean) prints the theorem statements and axiom dependencies. Compile the first file to Ternary23.olean in the current directory, include that directory in LEAN_PATH, and run the second in the same Mathlib environment. The recorded output is [Axioms.out](Axioms.out). The proofs use propext, Classical.choice and Quot.sound. The enumeration of smaller codes and exclusion of lifts remain outside the Lean kernel.
