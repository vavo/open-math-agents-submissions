import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

namespace Cover
open Finset
variable {α : Type} [AddCommGroup α] [DecidableEq α]

def total (B : Finset α) : α := ∑ x ∈ B, x

def reached (A : Finset α) (r : α) : Prop :=
  ∃ B : Finset α, A ⊆ B ∧ B.card = A.card + 1 ∧ total B = r

theorem one_step (A : Finset α) (r : α) :
    reached A r ↔ r - total A ∉ A := by
  constructor
  · rintro ⟨B,sub,size,rfl⟩
    obtain ⟨x,hx,hB⟩ := exists_eq_insert_iff.mpr ⟨sub,size.symm⟩
    subst B
    simpa [total,sum_insert hx] using hx
  · intro h
    refine ⟨insert (r-total A) A, subset_insert _ _, card_insert_of_notMem h, ?_⟩
    unfold total at *
    rw [sum_insert h]
    abel

theorem miss (B : Finset α) (r x : α) (hx : x ∈ B) :
    ¬ reached (B.erase x) r ↔ r ≠ total B ∧ x + (r - total B) ∈ B := by
  have eq : r - total (B.erase x) = x + (r - total B) := by
    have aux : x + total (B.erase x) = total B := add_sum_erase B (fun t => t) hx
    rw [← aux]
    abel
  rw [one_step,not_not,eq,mem_erase]
  simp [sub_eq_zero]

#print axioms one_step
#print axioms miss
end Cover
