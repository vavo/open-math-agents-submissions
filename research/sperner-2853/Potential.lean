import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cross
open Finset
variable {α ι : Type} [DecidableEq α]
variable (I : Finset ι) (F : ι → Finset α) (w : ι → ℚ) (red : ι → Bool)
def load (x : α) : ℚ := ∑ i ∈ I, if x ∈ F i then w i else 0
def shared (x y : α) : ℚ := ∑ i ∈ I, if x ∈ F i ∧ y ∈ F i then w i else 0
def trial (z : ℚ) (x y : α) : ℚ :=
  ∑ i ∈ I, if red i then
      if y ∈ F i then 0 else if x ∈ F i then z*w i else w i
    else
      if x ∈ F i then 0 else if y ∈ F i then z*w i else w i

theorem trial_sum (z : ℚ) (x y : α) :
    trial I F w red z x y + trial I F w red z y x =
    2 * (∑ i ∈ I, w i) + (z-2)*(load I F w x + load I F w y) - 2*(z-1)*shared I F w x y := by
  unfold trial load shared
  simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : x ∈ F i <;> by_cases b : y ∈ F i <;> cases c : red i <;>
    simp [a,b] <;> ring

theorem sparse (z : ℚ) (x y : α)
    (h : ∑ i ∈ I, w i ≤ trial I F w red z x y)
    (g : ∑ i ∈ I, w i ≤ trial I F w red z y x) :
    2*(z-1)*shared I F w x y ≤ (z-2)*(load I F w x + load I F w y) := by
  linarith only [trial_sum I F w red z x y,h,g]

#print axioms trial_sum
#print axioms sparse
end Cross
