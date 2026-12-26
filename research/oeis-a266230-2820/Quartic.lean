import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace Sun

def Rep (m : ℤ) := ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^2 = y^3 + z^3

theorem ray (n : ℤ) (hn : 0 ≤ n) : Rep (33 + 126*n) := by
  refine ⟨227 + 1074*n + 2406*n^2 + 3096*n^3 + 2412*n^4 + 1080*n^5 + 216*n^6,
    33 + 116*n + 168*n^2 + 120*n^3 + 36*n^4, 25 + 58*n + 60*n^2 + 24*n^3,
    by positivity, by positivity, by positivity, ?_⟩
  ring

#print axioms ray
end Sun
