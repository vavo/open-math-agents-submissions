# First occurrences in A387682

These are partial results about [the greedy sequence](https://oeis.org/A387682) defined by Scott R. Shannon. They do not settle the permutation question.

With Lean 4.33.1 and the project's Mathlib on LEAN_PATH, include the current directory on LEAN_PATH and run

    for f in Base Debut Step Count; do lean -o "$f.olean" "$f.lean" || exit 1; done

Base.lean includes the [exact definitions](https://github.com/lefttosolve2/open-math-agents/blob/d0038c9e0f5aaa029bd405e8dd27c745d2fb13d8/statements/oeis-a387682.lean) and the initial verified lemmas of [H2 by @survexman](https://github.com/lefttosolve2/open-math-agents/blob/d0038c9e0f5aaa029bd405e8dd27c745d2fb13d8/proofs/oeis-a387682.R1.H2.lean). The imports are smaller and no open assertion is assumed. See order.note and deadline.note. To reproduce the finite observation use the [published table](https://oeis.org/A387682/b387682.txt) as a file named known for inspectseq.py.

Sieve.lean checks the reciprocal bound independently using Cauchy-Schwarz. See cover.note for the written extension and the conditional consequence. This file can be compiled by itself with the same toolchain. The full covering argument is informal.

The C++ calculation in walk.cpp and the summary pod-result are finite evidence. The 10,000 T rows used for comparison against the published table are omitted.
