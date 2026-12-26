# A080070 • Terminal leaves and symmetry

Local Lean 4.33.1 results for the registered tree recursion. The last leaf of the original forest is the first leaf of its reflection W. The function gap n counts the steps to the next such occurrence for n positive. Theorem first_visit proves existence and minimality. Theorem sharp gives the upper bound n and characterizes equality exactly by forest symmetry. This is a reduction, with the global exclusion still open.

    lean Gap.lean

The only import is Init. The file uses the original tree, word, two reflections, forest append and seqT definitions, with local notation for natural numbers. Source and boundary review in scope.md. No upstream checker verdict.

Exclusion.lean strengthens the bound to a dichotomy for every positive start. Either gap n = n or gap n ≤ n − 2. Theorem excluded rules out n − 1 by tracking the absence of a middle leaf or a lone internal vertex through each reflection. This is a local Lean check, including the two sides of the equivalence in sharp. Compile with

    lean -o Gap.olean Gap.lean
    LEAN_PATH=. lean Exclusion.lean

Return.lean verifies the Dyck word bridge, first five cases, and the reduction from the full conjecture to finding a terminal-leaf visit in [n+1,2n−2] for each n ≥ 5. The four-element set is written as a disjunction. That interval claim remains open.

    LEAN_PATH=. lean -o Exclusion.olean Exclusion.lean
    LEAN_PATH=. lean Return.lean

## A cycle criterion

Compile Return.lean to Return.olean and then compile Cycles.lean with LEAN_PATH=. Theorem classify gives the equivalence between symmetry at n and existence of an arbitrary forest of size n+1 with at most two roots throughout its forward orbit under N = plane reflection after binary mirror. The argument uses the two-root traversal observation of @ksepehr (also used in ddanila's Orbit.lean). The new necessity argument starts with an arbitrary forest and forces its first child forest by induction on size.

## Failure of counting alone

The proposed cycle on n+1 vertices has top child-size lists (n) and (i,n−1−i) for 0≤i<n. Count all other nonempty sibling lists. Each positive entry b corresponds to a list with b vertices below a parent. The lists must be regular (no middle leaf or lone internal sibling) and occur in reflected pairs except along the central axis of the symmetric child forest under (n). Those axis lists are palindromes starting at total n. An odd-length list continues the axis at its middle entry if positive. An even length ends the axis.

At a vertex let a,b,c be the sizes of the earlier sibling forest, child forest and later sibling forest. Under N the first two become b,c. Consequently over the orbit the histogram of (a,b) must equal that of (b,c). This condition together with the list counts and reflection constraints still allows spurious integer solutions.

Run python3 audit.py with assertions enabled. It uses the standard library to check the six integer certificates in receipt1 independently of the optimization code. It enumerates all 58,786 size-11 forests and checks that every orbit reaches at least three roots. The size-11 certificate therefore shows a genuine limitation of this counting method. No disproof of the conjecture. File census.py is the search used on the pod with existing SciPy. The final two integer optimization runs reached their time limit and are inconclusive. No conclusion uses numerical infeasibility.
