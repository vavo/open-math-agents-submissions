# Disjoint losses in saturated Sperner families

The requested exponent above one half remains open. This directory contains research lemmas only. See scope.md for the original question.

Compile Packing2.lean then Drops.lean with Lean 4.33.1 and Mathlib. The outputs record the axioms used. Cross.pack finds witnesses with disjoint traces on a fixed opposing set by deleting the previous traces. Cross.conflict concatenates the two chains, using a missing homogeneous element to ensure strict inclusion in the middle. Cross.many_losses shows that every trace in the packing separately destroys the specified rank. This also holds when the high certificate supports a longer chain than the forbidden threshold requires.

The robustness hypothesis quantifies over deletions of a prescribed size. It is not an unconditional bound on the exponential growth rate. Desk notes 3215420 and 3215524.
