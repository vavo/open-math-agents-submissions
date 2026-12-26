import Base
open Finset
namespace Signed

lemma triangle (s : Finset ℤ) (h : ∀ x ∈ s, 0 < x) :
    (s.card : ℤ) * (s.card + 1 : ℤ) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ne
    · simp [e]
    let m := s.max' ne
    have hm : m ∈ s := max'_mem _ _
    have sub : s ⊆ Icc (1 : ℤ) m := by
      intro i hi
      exact mem_Icc.mpr ⟨h i hi,le_max' s i hi⟩
    have cm := card_le_card sub
    rw [Int.card_Icc] at cm
    have pos := h m hm
    have prev := ih _ (erase_ssubset hm) (fun i hi => h _ (mem_of_mem_erase hi))
    have hc := card_erase_add_one hm
    have eq : (s.card : ℤ) = ((s.erase m).card : ℤ)+1 := by omega
    rw [← add_sum_erase _ _ hm,eq]
    have u : ((s.erase m).card : ℤ)+1 ≤ m := by omega
    nlinarith

lemma cap (N : ℕ) : 2 * ∑ x ∈ Icc (1:ℤ) N, x ≤ (N:ℤ) * (N+1:ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Icc (1:ℤ) (N+1:ℕ) = insert (N+1:ℤ) (Icc (1:ℤ) N) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [e,sum_insert (by simp),Nat.cast_succ]
    linarith

lemma image_bound (s : Finset ℤ) (f : ℤ → ℤ) (inj : Set.InjOn f ↑s)
    (pos : ∀ i ∈ s, 0 < f i) :
    (s.card : ℤ)*(s.card+1:ℤ) ≤ 2 * ∑ i ∈ s, f i := by
  have b := triangle (s.image f) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact pos i hi)
  rw [sum_image inj,card_image_of_injOn inj] at b
  exact b

#print axioms triangle
end Signed
