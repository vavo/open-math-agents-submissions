# MSE 1022617, partial work

Source question by Jaycob Coleman. Scope in scope.md. No complete proof or official verdict. Base.lean has the exact definitions at upstream 95342f806b3e29de346ac53abc78c2fb0badc982 with reduced imports. Compile Base, Shield and Horizon in that order with Lean 4.33.1 and Mathlib in LEAN_PATH. The proofs use only the standard three axioms. Safe.shift and horizon handle arbitrary absent cells after the end of the specified prefix.

For the finite certificates build certificate.cpp with g++ -O3 -std=c++17. Source hash and output in receiptC from solcert1022617-1798289076. Check data.note for interpretation. Each row after the prime gaps discards the entire suffix from the first position having no known successor. Prime enumeration and finite transformations are numerical.

Compile Pulse, Cycle, Extend after Horizon. Given the three entries stated in cycle.note, the right endpoint r+L extends by at least two. This allows unbounded positive entries locally. It does not establish a global chain of certificates. Desk notes 3185283, 3185338, 3185427.

## Positive entries arbitrarily far right

Desk 3185491 and 3185722. From Pulse, compile Count, Sparse, Scale, Slow, Tail, Constant, Positive and Core in order. Scale imports Mathlib.NumberTheory.Chebyshev. The local proof positive_tail is unconditional. exact_core is an equivalence, so what remains is obstruction_free in Core.lean. No assertion that every entry exists. Source case analysis matches the first-successor rule in the existing R1 reduction by DanielZagaynov. The counting proof uses no prime tuple theorem.
