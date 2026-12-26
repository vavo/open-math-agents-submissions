import Stream

namespace Entry

-- Every demanded value has its own exit from a pair coprime to m.
theorem aggregate {m n : ℕ} (hm : 1 < m) (miss : ∀ i, v i ≠ m)
    (D : Finset ℕ) (all : ∀ a ∈ D, ∃ p k : ℕ, k ≤ n ∧ p.Prime ∧
      freeAt m p k ∧ packet m p a ∧ a < v (k+3)) :
    D.card ≤ ((Finset.range n).filter fun j =>
      (v (j+1)).Coprime m ∧ (v (j+2)).Coprime m ∧
      ¬ (v (j+3)).Coprime m ∧ (v (j+4)).Coprime m).card := by
  apply le_trans _ (Finset.card_image_le (f := fun i => v (i+3)))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨p,k,hk,hp,h,pa,lt⟩ := all a ha
  obtain ⟨j,hj,hfree,eq⟩ := forced_before hm miss hp h pa lt
  obtain ⟨b,e,t,_,mb,_,hs⟩ := pa
  have div : m ∣ v (j+3) := by rw [eq,hs];exact mb.trans (dvd_mul_right _ _)
  have ng : ¬ (v (j+3)).Coprime m := by
    intro co
    have mm : Nat.gcd m m = 1 := co.coprime_dvd_left div
    rw [Nat.gcd_self] at mm
    exact hm.ne' mm
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    hfree.2.1,hfree.2.2,ng,(outside miss div).2.2⟩,eq⟩

#print axioms aggregate
end Entry
