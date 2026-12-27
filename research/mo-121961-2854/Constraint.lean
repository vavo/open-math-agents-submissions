import Average
import Mathlib.Algebra.Group.Fin.Basic

namespace OMA.S_mo_121961

def IsCover (n : ℕ) (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.card = n / 2) ∧
    ∀ A : Finset (Fin n), A.card = n / 2 - 1 →
      ∃ B ∈ blocks, A ⊆ B

open Finset Cover

theorem spread {n : ℕ} [NeZero n] (two : 2 ≤ n)
    {C : Finset (Finset (Fin n))} (cov : IsCover n C)
    (G E : Finset (Finset (Fin n))) (r : Fin n) (l t : ℕ)
    (blocks : ∀ B ∈ G, B.card = n/2)
    (good : ∀ B ∈ G, l ≤ (useful r B).card)
    (typ : ∀ B ∈ C, B ∉ E → (useful r B).card ≤ t) :
    G.card*l ≤ ((C.filter (fun B => r ≠ total B)).card*t + E.card*(n/2))*(n-n/2+1) := by
  classical
  let U := (univ.powersetCard (n/2-1) : Finset (Finset (Fin n))).filter fun A => ¬ reached A r
  have card : ∀ A ∈ U, A.card = n/2-1 := fun _ ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have up := mass C U E r (n/2) t (fun _ ha => (mem_filter.mp ha).2) (by
    intro A h
    obtain ⟨B,hB,sub⟩ := cov.2 A (card A h)
    refine ⟨B,hB,sub,?_⟩
    rw [cov.1 B hB,card A h]
    omega) cov.1 typ
  refine le_trans ?_ (Nat.mul_le_mul_right _ up)
  apply many_misses G U r l _ good
  · intro B hb x hx
    obtain ⟨xB,rest⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩, (miss B r x xB).mpr rest⟩
    rw [card_erase_of_mem xB, blocks B hb]
  · intro A ha
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card A ha]
    omega

#print axioms spread
end OMA.S_mo_121961
