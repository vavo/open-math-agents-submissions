# MO 514729

[Source](https://mathoverflow.net/questions/514729). The target is concavity of the entropy of a weighted sum of independent bits with one common bias. The counterexample in the discussion varies the biases separately.

The two desk notes in reduce.note and slice.note explain the lift to a sum that reveals the number of successes and a sufficient discrete inequality. They are written arguments. The lift makes no appeal to the heterogeneous variant.

For n labels and a uniform k-element subset, write h(k) for the entropy of its sum and g(k) for log binom(n,k) minus h(k). If the output determines the count, the original entropy is n times binary entropy minus the binomial average of g. The curvature condition is

    (k+1)(n−1−k) (2g(k+1)−g(k)−g(k+2)) ≤ n  for 0 ≤ k ≤ n−2.

This still needs a proof for arbitrary weights. The general problem remains open in this work.

## Computations

Build each C++ file separately with g++ -O3 -fopenmp -std=c++17. The numbered receipts are in order of cyclic, signed, layers, sym, rank. Each receipt includes the hash of the exact source. The computations use floating point and cannot certify a proof. A projected cyclic violation would still need lifting to the original integer problem. Signed inputs admit the independent-copy construction described in reduce.note. Neither search found a positive second derivative exceeding 1e-7.

The layer searches use integer multiplicities and floating-point logarithms. They test the stronger condition that h is discretely concave. The signed symmetric search and the finite primitive enumeration were motivated by nearly flat central layers. See experiment.note for bounds. Python layer.py independently computes the quantities on small nonnegative inputs.

Criterion.lean proves the analytic implication in Lean 4.33.1. Layer.avg recursively computes the Bernstein average. Layer.criterion uses n+2 labels to avoid natural subtraction. It gives concavity on the closed interval from the pointwise second-difference hypothesis on g. The reduction from the weighted sum and the combinatorial bound are separate from this analytic implication. See Criterion.out for the axioms.

## Conditional covariance approach

See pair.note for a second formula for curvature, plus the failed pointwise bound. The estimate in correlation.note applies when the sum reveals the count. Both are written arguments. The exact rational enumeration in posterior.py computes the mean positive off-diagonal covariance at each fixed count. For six consecutive labels the ratio test already fails at the fair bias. This does not disprove the question.
