import Support
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card

namespace Cover
open Finset
variable {α : Type} [AddCommGroup α] [DecidableEq α]

theorem many_misses [Fintype α] (G U : Finset (Finset α)) (r : α) (l d : ℕ)
    (good : ∀ B ∈ G, l ≤ (useful r B).card)
    (keep : ∀ B ∈ G, ∀ x ∈ useful r B, B.erase x ∈ U)
    (room : ∀ A ∈ U, (univ \ A).card ≤ d) :
    G.card*l ≤ U.card*d := by
  let f : (Σ _ : Finset α, α) → (Σ _ : Finset α, α) := fun p => ⟨p.1.erase p.2,p.2⟩
  let g : (Σ _ : Finset α, α) → (Σ _ : Finset α, α) := fun p => ⟨insert p.2 p.1,p.2⟩
  have lower : G.card*l ≤ (G.sigma (useful r)).card := by
    rw [card_sigma]
    simpa using sum_le_sum good
  have upper : (U.sigma (fun A => univ \ A)).card ≤ U.card*d := by
    rw [card_sigma]
    simpa using sum_le_sum room
  refine lower.trans (le_trans ?_ upper)
  have back : ∀ p ∈ G.sigma (useful r), g (f p) = p := by
    rintro ⟨B,x⟩ hp
    have hx : x ∈ B := (mem_filter.mp (mem_sigma.mp hp).2).1
    simp [g,f,insert_erase hx]
  apply card_le_card_of_injOn f
  · rintro ⟨B,x⟩ hp
    obtain ⟨h,hx⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨keep B h x hx, mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩
  · intro p hp q hq eq
    exact (back p hp).symm.trans ((congrArg g eq).trans (back q hq))

#print axioms many_misses
end Cover
