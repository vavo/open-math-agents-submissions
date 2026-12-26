import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Columns

/-- The bottom and top slope contributed by a chord with scale d.
Ordering the four endpoints this way assumes both chords are co-oriented. -/
def aligned (l h : Fin 8 → ℝ) (i j k m : Fin 8) (d e : ℝ) :=
  e * (h j - l i) = d * (h m - l k) ∧
  e * (l j - h i) = d * (l m - h k)

-- Site order as printed in S8 on page 16 of arXiv:2610.38864.
theorem rigidity (l h : Fin 8 → ℝ) (le : ∀ i, l i ≤ h i)
    (a : aligned l h 0 2 4 6 1 1)
    (b : aligned l h 0 4 2 6 1 1)
    (c : aligned l h 0 5 1 6 1 1)
    (d : aligned l h 0 6 5 7 2 1)
    (e : aligned l h 1 2 4 5 1 1)
    (f : aligned l h 1 3 4 7 1 2)
    (g : aligned l h 1 4 2 5 1 1)
    (p : aligned l h 1 5 6 7 2 1)
    (q : aligned l h 1 7 3 5 3 1)
    (r : aligned l h 2 7 3 6 2 1) :
    l = h ∧ ∃ x y z : ℝ,
      l 0 = -y + z ∧ l 1 = 3*x - y + z ∧ l 2 = -4*x + z ∧
      l 3 = z ∧ l 4 = 6*x + z ∧ l 5 = -x + y + z ∧
      l 6 = 2*x + y + z ∧ l 7 = 2*y + z := by
  unfold aligned at *
  have he : l = h := by
    funext i
    fin_cases i <;> linarith! [le 3, le 6]
  subst h
  refine ⟨rfl, (l 1 - l 0)/3, l 3 - l 0, l 3, ?_⟩
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms rigidity
end Columns
