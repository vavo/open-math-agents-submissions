# A260896 • No bounded-gap cover for the critical indices

The two notes give a written argument excluding every bounded set of values of |k²−2h²| as a solution to all the remaining critical Pell indices. The second note makes the obstruction effective. Neither note excludes witnesses of unbounded gap. The original conjecture remains open.

Lean 4.33.1 checked the integral part of the second argument locally. It uses the standard axioms and no Mathlib imports.

    lean Barrier.lean

The input hypotheses in PellBarrier.small are an upper bound on half the trace, a lower bound coming from a nonzero multiple and a distance to a multiple of 2g². The proof reduces the unrestricted inputs to a finite box and checks it with the kernel. The Pell-unit identities and real inequalities used to obtain these hypotheses remain on paper. No official checker result.
