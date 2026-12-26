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
