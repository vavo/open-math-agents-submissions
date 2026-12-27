import Mathlib.Data.Finset.Card

namespace Cover
open Finset
variable {α : Type} [DecidableEq α]

/-- Deletions whose labels still determine the surviving marked positions. -/
def stable (B K : Finset α) (label : Finset α → Finset α) : Finset α :=
  K.filter fun x => K.erase x ⊆ label (B.erase x)

theorem separate (B K : Finset α) (label : Finset α → Finset α)
    (sub : ∀ A, label A ⊆ A) :
    Set.InjOn (fun x => label (B.erase x)) ↑(stable B K label) := by
  intro x hx y hy eq
  by_contra ne
  have hyK : y ∈ K := (mem_filter.mp hy).1
  have h : y ∈ label (B.erase x) :=
    (mem_filter.mp hx).2 (mem_erase.mpr ⟨Ne.symm ne, hyK⟩)
  rw [show label (B.erase x) = label (B.erase y) from eq] at h
  exact notMem_erase y B (sub _ h)

theorem distinct_lower_bound (B K : Finset α) (label : Finset α → Finset α)
    (sub : ∀ A, label A ⊆ A) (incl : K ⊆ B) :
    (stable B K label).card ≤ (B.image (fun x => label (B.erase x))).card := by
  rw [← card_image_of_injOn (separate B K label sub)]
  exact card_le_card (image_mono (fun x => label (B.erase x)) (show stable B K label ⊆ B from (filter_subset _ _).trans incl))

#print axioms distinct_lower_bound
end Cover
