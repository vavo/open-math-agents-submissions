import Blocks
open Finset
namespace OMA.S_oeis_a399903

lemma least_le {u k : ℕ} {f : ℕ → ℕ} (hk : IsLeast {x | Fresh f u x} k) :
    k ≤ u+1 := by
  have h : Ico 1 k ⊆ (range u).image f := by
    intro z hz
    obtain ⟨p,lt⟩ := mem_Ico.mp hz
    by_contra e
    apply lt.not_ge
    apply hk.2
    exact ⟨p,fun j hj he => e (mem_image.mpr ⟨j,mem_range.mpr hj,he⟩)⟩
  have t := card_le_card h
  rw [Nat.card_Ico] at t
  have g := card_image_le (s := range u) (f := f)
  rw [card_range] at g
  omega

lemma charge {a : ℕ → ℕ → ℕ} {r u k H : ℕ}
    (hh : IsLeast {x | Helper a r u k x} H)
    (B : Finset ℕ)
    (full : ∀ y, sumPrefix a r u < y → y ≤ sumPrefix a r u+H+k →
      ¬ Available a r y → y ∈ B) :
    H ≤ u+2+2*B.card := by
  let s := sumPrefix a r u
  let U := insert k ((range u).image (a r))
  let V := B.image (fun y => y-s)
  let W := B.image (fun y => y-(s+k))
  have h : Ico 1 H ⊆ U ∪ V ∪ W := by
    intro z hz
    obtain ⟨p,lt⟩ := mem_Ico.mp hz
    by_cases hu : z ∈ U
    · exact mem_union_left _ (mem_union_left _ hu)
    by_cases v : Available a r (s+z)
    · by_cases w : Available a r (s+z+k)
      · apply False.elim
        apply lt.not_ge
        apply hh.2
        simp only [U,mem_insert,mem_image,mem_range,not_or] at hu
        exact ⟨⟨p,fun j hj he => hu.2 ⟨j,hj,he⟩⟩,hu.1,v,w⟩
      · apply mem_union_right
        exact mem_image.mpr ⟨s+z+k,full _ (by unfold s; omega) (by unfold s; omega) w,by omega⟩
    · apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨s+z,full _ (by unfold s; omega) (by unfold s; omega) v,by omega⟩
  have t := card_le_card h
  rw [Nat.card_Ico] at t
  have e : U.card ≤ u+1 := by
    exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_range u).le) _)
  have v : V.card ≤ B.card := card_image_le
  have w : W.card ≤ B.card := card_image_le
  have l := card_union_le U V
  have m := card_union_le (U ∪ V) W
  omega

#print axioms charge
end OMA.S_oeis_a399903
