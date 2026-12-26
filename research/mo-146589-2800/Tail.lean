import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

namespace Tail

theorem complement {A S d e : ℤ} (h : d*e=A-1) (cond : S ∣ 2*A*d-3*A+e) :
    S ∣ (4*A*d-3*A)^2 - A*(A+8) ∧ S ∣ (2*e-3*A)^2 - A*(A+8) := by
  obtain ⟨z,hz⟩ := cond
  constructor
  · refine ⟨8*A*d*z, ?_⟩
    linear_combination 8*A*d*hz - 8*A*h
  · refine ⟨4*e*z, ?_⟩
    linear_combination 4*e*hz - 8*A*h

#print axioms complement
end Tail
