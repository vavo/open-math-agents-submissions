import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
namespace OMA.S_oeis_a402170

/-- `S` is the additive (sum) variant of the A402170 array. -/
def IsSumArray (S : ℕ → ℕ → ℕ) : Prop :=
  (∀ n : ℕ, S n 0 = 1) ∧ (∀ k : ℕ, S 0 k = 1) ∧
    ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      IsLeast {v : ℕ | 1 ≤ v ∧ ∀ i < n, ∀ j < k, v + S i j ≠ S i k + S n j} (S n k)

end OMA.S_oeis_a402170
