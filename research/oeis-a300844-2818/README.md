# A300844 partial results

The two universality claims remain open. Source comparison in scope.md, main d9793753a4f8928ad975f276ed11c9f43367b658.

Compile Shared, Cone, Regular in that order with Lean 4.33.1 and Mathlib in LEAN_PATH. Shared uses the existence predicates in the two clauses of the exact upstream target. It proves the recurrence invariant and verifies the witnesses. Cone and Regular prove the conic reduction and its nondegeneracy. Standard axioms only. The counting in height.note and small.note is on paper. Desk 3184793, 3184826 and 3184827.

For the numerical result (desk 3184693) compile norms.cu with nvcc -O3 -arch=native -std=c++17 and run. Job solnorm300844-1798288079. See receiptN for the source SHA-256, output and time. One bit per partial norm. The weighted root must pass exact integer equality. Only the histogram skips multiples of 16. The first field after missed is a sentinel N+1 when there are no misses. The hard w diagnostic only tracks w at least 8000. No official checker verdict or upstream submission.

Seeds.lean imports Shared. It supplies primitive-at-p inputs for the lifting obstruction, desk 3184938. The classification of polynomial transformations is on paper and applies to a finite list lifting every input witness, with the weighted root included among outputs. It does not preclude another witness for the same input n.
