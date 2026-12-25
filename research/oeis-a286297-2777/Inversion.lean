import Marks
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.GreedyQueens
open OMA.S_oeis_a286297 Finset

/-- x is the ascending diagonal, d is a positive distance to the left. -/
def leftAt (k : ℕ) (x d : ℤ) : Prop := mark k (x+d) (-d)

/-- A completed overtake. The earlier occurrence in the farther column
forces a lower value, a row blocker, or an opposite-diagonal blocker. -/
theorem parent {k : ℕ} {x z d j : ℤ} (hd : 0 < d) (hj : d < j)
    (hx : x < z) (m : leftAt k x j) (n : leftAt k z d) :
    a (idx (x+d) (-d)) < k ∨
    ∃ y l : ℤ, leftAt k y l ∧ d < l ∧ y < x ∧ (x = y+(l-d) ∨ x = y+2*(l-d)) := by
  have hn := m.1
  rcases lt_trichotomy (a (idx (x+d) (-d))) k with h|h|h
  · exact Or.inl h
  · have u := unique n (show mark k (x+d) (-d) from ⟨by omega, by omega,h⟩) (by omega)
    omega
  obtain ⟨t,q,b,earlier,blocks⟩ := prior (by omega) (by omega) h
  have u := unique m b (by omega)
  have v := unique n b (by omega)
  refine Or.inr ⟨t+q,-q,?_,by omega,by omega,by omega⟩
  simpa [leftAt] using b

/-- An inversion's supply of child durations minus its own duration,
expressed using the reversed lengths in the other two projections. -/
theorem balance (t g : ℤ) :
    max (t-g) 0 + max (t-2*g) 0 - t =
      t - 3*g + max (g-t) 0 + max (2*g-t) 0 := by
  omega

#print axioms parent
#print axioms balance
end OMA.GreedyQueens
