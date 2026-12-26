import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
namespace OMA.S_oeis_a274318

/-- Cell `(n', k')` is filled before cell `(n, k)`: antidiagonals in increasing order, each
read upwards (decreasing row index). -/
def Precedes (n' k' n k : ℕ) : Prop :=
  n' + k' < n + k ∨ (n' + k' = n + k ∧ n < n')

/-- Cells `(n', k')` and `(n, k)` lie in a common row, column, antidiagonal or diagonal. -/
def SameLine (n' k' n k : ℕ) : Prop :=
  n' = n ∨ k' = k ∨ n' + k' = n + k ∨ n' + k = n + k'

/-- `T` satisfies the greedy rule of A269526 at every cell with `n, k ≥ 1`. -/
def IsSudokuArray (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    T n k = sInf {v : ℕ | 1 ≤ v ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ v}

end OMA.S_oeis_a274318
