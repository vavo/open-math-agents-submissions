import Early
open Finset
namespace OMA.S_oeis_a055180

def support (t : ℕ) := (stage t).toFinset
def printed (i a b : ℕ) := (Ico a b).image (fun t => (stage t).count i)

lemma positive_after {i a t : ℕ} (hi : i ∈ support a) (ht : a ≤ t) :
    0 < (stage t).count i := by
  have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hi)
  exact lt_of_lt_of_le hp (nondec i ht)

lemma printed_card {i a b : ℕ} (hi : i ∈ support a) : (printed i a b).card = b-a := by
  rw [printed, card_image_of_injOn, Nat.card_Ico]
  have grow' (s t : ℕ) (hs : a ≤ s) (hlt : s < t) :
      (stage s).count i < (stage t).count i := by
    have h := List.count_pos_iff.mp (positive_after hi hs)
    have : (stage (s+1)).count i ≤ (stage t).count i := nondec i hlt
    rw [step, if_pos h] at this
    omega
  intro s hs t ht he
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((grow' s t (mem_Ico.mp hs).1 h).ne he)
  · exact h
  · exact False.elim ((grow' t s (mem_Ico.mp ht).1 h).ne he.symm)

lemma printed_subset {i a b : ℕ} (hi : i ∈ support a) : printed i a b ⊆ support b := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨h,k⟩ := mem_Ico.mp ht
  apply List.mem_toFinset.mpr
  have hh := report_mem (positive_after hi h) t rfl
  exact List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hh)
    (nondec _ (show t+1 ≤ b from k)))

lemma timely {x i a b d t : ℕ} (hi : i ∈ support a)
    (hsize : ((support t).filter (· < x)).card ≤ b+d-a)
    (ht : a ≤ t) (he : (stage t).count i = x) (hab : a ≤ b) :
    t ≤ b+d := by
  have sub : printed i a t ⊆ (support t).filter (· < x) := by
    intro y hy
    refine mem_filter.mpr ⟨printed_subset hi hy, ?_⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨l,g⟩ := mem_Ico.mp hu
    have h := List.count_pos_iff.mp (positive_after hi l)
    have hgt : (stage (u+1)).count i ≤ (stage t).count i := nondec i g
    rw [step, if_pos h] at hgt
    omega
  have := (card_le_card sub).trans hsize
  rw [printed_card hi] at this
  omega

lemma misses {i a b d : ℕ} (hi : i ∈ support a) (size : (support b).card = b-a+d) :
    (support b \ printed i a b).card = d := by
  rw [card_sdiff_of_subset (printed_subset hi), printed_card hi, size]
  omega

end OMA.S_oeis_a055180
#print axioms OMA.S_oeis_a055180.timely
#print axioms OMA.S_oeis_a055180.misses
