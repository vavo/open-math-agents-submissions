import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
namespace OMA.S_oeis_a399908

/-- The sum of the first k entries of row r. -/
def partialSum (rows : ℕ → ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, rows r j

/-- A new term is positive, unused in this row, and avoids all earlier
nonempty partial sums. -/
def allowed (rows : ℕ → ℕ → ℕ) (r k m : ℕ) : Prop :=
  0 < m ∧ (∀ j < k, rows r j ≠ m) ∧
    ∀ s < r, ∀ j : ℕ, 0 < j →
      partialSum rows r k + m ≠ partialSum rows s j

def greedy (rows : ℕ → ℕ → ℕ) : Prop :=
  ∀ r k, IsLeast {m : ℕ | allowed rows r k m} (rows r k)

end OMA.S_oeis_a399908
