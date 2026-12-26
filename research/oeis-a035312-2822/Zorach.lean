import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace OMA.S_oeis_a035312

/-- Row `n` built from first entry `x` and the previous row of `T`. -/
def rowFrom (T : ℕ → ℕ → ℕ) (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | (k + 1) => rowFrom T n x k + T (n - 1) k

/-- `x` is an admissible first entry for row `n`. -/
def Admissible (T : ℕ → ℕ → ℕ) (n x : ℕ) : Prop :=
  1 ≤ x ∧ ∀ k ≤ n, ∀ i < n, ∀ j ≤ i, rowFrom T n x k ≠ T i j

/-- `T` is the Zorach additive triangle. -/
def IsZorach (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ, Admissible T n (T n 0) ∧ (∀ x < T n 0, ¬ Admissible T n x) ∧
    ∀ k ≤ n, T n k = rowFrom T n (T n 0) k

end OMA.S_oeis_a035312
