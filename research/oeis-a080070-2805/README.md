# A080070 • Terminal leaves and symmetry

Local Lean 4.33.1 results for the registered tree recursion. The last leaf of the original forest is the first leaf of its reflection W. The function gap n counts the steps to the next such occurrence for n positive. Theorem first_visit proves existence and minimality. Theorem sharp gives the upper bound n and characterizes equality exactly by forest symmetry. This is a reduction, with the global exclusion still open.

    lean Gap.lean

The only import is Init. The file uses the original tree, word, two reflections, forest append and seqT definitions, with local notation for natural numbers. Source and boundary review in scope.md. No upstream checker verdict.
