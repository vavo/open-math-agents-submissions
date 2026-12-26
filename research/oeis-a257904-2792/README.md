# OEIS A257904, signed differences

This is partial research on [A257904](https://oeis.org/A257904). The exact [root](https://github.com/lefttosolve2/open-math-agents/blob/94ebc148eb2cab7780863a981ffac84bbc4c4109/statements/oeis-a257904.lean) remains open. Core.lean uses the problem definitions credited to @max-otc and the initial lemmas from [R1 by @7fff-zip](https://github.com/lefttosolve2/open-math-agents/blob/94ebc148eb2cab7780863a981ffac84bbc4c4109/reductions/oeis-a257904.R1.lean).

Compile Core, Front, Trail, Transfer and Uniform in this order with Lean 4.33.1 and the corresponding Mathlib. Put the working directory on LEAN_PATH. Each new result has a local axiom report. These are research files outside the official submission process.

* Front.earlier traces a skipped positive value x below the source z back to a drop of at least z−x landing below x. Front.record shows that a new minimum signed jump lands at the smallest unused positive value.
* Trail.liftRun and Trail.extend show how a run lifts to larger initial values. A sufficiently large first value adds one move to reach 1. A sufficiently large initial difference behaves like 0 for a fixed finite prefix.
* Trail.uniform proves that if a fixed nonzero signed difference appears for every pair of nonnegative seeds, one deadline works simultaneously for all seeds. Establishing that it appears remains the open step.

The CPU calculations in gaps.cpp and seeds.cpp record bounds on finite samples. The second covers seeds 0 through 512 on each axis, with 2048 terms. Run checkreceipts.py to verify the source hashes, completion and durations. The delayed difference −63 for (119,232) appears at term 2241 in late.py. Desk notes 3166425, 3166486, 3166586, 3166587 and 3166589.
