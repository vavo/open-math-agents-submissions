# Recamán witness-descent, sharpness in Section 7.1

[Tight.lean](Tight.lean) proves equality for every concatenation of the words `+`, `-+++` and `--++++-+++`. This proves the sharpness observation checked up to eight blocks in [Chardine, arXiv 2612.03291v1](https://arxiv.org/abs/2612.03291v1). It leaves the general conjecture open.

The cut invariant says every past height is lower and every suffix has nonnegative area relative to its own start. This rules out witnesses crossing the block boundary. The proof uses the upstream definitions and Lean 4.33.1 with narrowed imports. See [Tight.out](Tight.out) for the axiom check.
