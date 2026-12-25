# Recamán witness-descent, sharpness in Section 7.1

[Tight.lean](Tight.lean) proves equality for every concatenation of the words `+`, `-+++` and `--++++-+++`. This proves the sharpness observation checked up to eight blocks in [Chardine, arXiv 2612.03291v1](https://arxiv.org/abs/2612.03291v1). It leaves the general conjecture open.

The cut invariant says every past height is lower and every suffix has nonnegative area relative to its own start. This rules out witnesses crossing the block boundary. The proof uses the upstream definitions and Lean 4.33.1 with narrowed imports. See [Tight.out](Tight.out) for the axiom check.

## Necessary conditions at a first violation

[First.lean](First.lean) proves that each witness of a first violating step spans at most one unwitnessed up-step. Either the walk tied earlier at the same height, with no unwitnessed rise between, or it ends in `-+++`. In the latter case the preceding prefix has deficit zero or one. With deficit one the prefix must supply both (height offset, signed area) pairs (2, -3) and (1, -2). With deficit zero at least one pair must be present. See [First.out](First.out).

## Long witnesses

For m divisible by 3 and at least 6 set k=m(m-4)/3. From zero, repeat `++---+` k times and follow by `-+++`. This ends at 2 with labels of heights zero and suffix areas 3k,3k-3,...,0 at the block starts.

Repeat a cycle X consisting of m downs, m ups and k copies of `-+`. The area of X relative to height zero is m(4-m)+3k=0. The last rise of the long climb and each subsequent rise have prefix areas -3k-1+3j (0 ≤ j ≤ k) and start at 1, so a prefix label supplies a witness. For j>K there is no height zero among the last K steps. With r cycles there are D=3k+1+r(m+k) descents. Taking r then m large makes the number of witnessed rises without a witness of delay ≤K at least (1-o(1))D.

[verifyres.py](verifyres.py) evaluates a related finite example directly from the definitions. At m=7, k=7 and r=3 the counts are D=64 and W=34 with 31 descents from the final height. Thus the proposed strengthening that would set aside all descents from the final height fails. The general family is a written argument.
