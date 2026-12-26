# A362373 and late first occurrences

Partial results by @vavo. Source.lean contains the definitions from [the upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/a51dc7e914b5c91bcc0620e29da9bfbf8e5780a3/statements/oeis-a362373.lean), credited to @trador01. Compile Source, Late, Escape and Lift in order on Lean 4.33.1 with Mathlib. Local checks with standard axioms. This is not a solution to the [OEIS conjecture](https://oeis.org/A362373).

For C=max(k,f(0),...,f(k)), any hit of k beyond C must be a new subtraction. Such a hit is the only occurrence anywhere. Thus every finite range is eventually left forever. Late.hit_iff reduces coverage beyond C to an exact offset at an index not previously visited. Late.lift exhibits such offsets from a pair of prior occurrences four apart. It does not prove that they occur for arbitrary k.

scope.py checks the [original table](https://oeis.org/A362373/b362373.txt) saved as b362373. The directory includes a separate bounded CPU search, arrivals.cpp and its receipt. The largest index was 67108864 and the least unseen value then was 221. pair.py checks predecessor patterns at index-sum steps. All computational evidence is separate from the Lean results.
