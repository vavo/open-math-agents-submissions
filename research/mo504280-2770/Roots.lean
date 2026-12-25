import Cute
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
namespace Cute

lemma fullDigits {b : ℕ} (hb : 1 < b) (k : ℕ) (hk : k ≤ b) (m : ℕ)  :
    ∃ x, m ≤ x ∧ 0 < x ∧ x < m+2*b^k ∧ ∀ d < k, d ∈ Nat.digits b x := by
  induction k generalizing m with
  | zero => exact ⟨m+1,by omega,by omega,by simp,by simp⟩
  | succ k ih =>
    let t := (m+b-1-k)/b
    have h1 : m ≤ k+b*t := by
      have := Nat.mod_add_div (m+b-1-k) b
      have := Nat.mod_lt (m+b-1-k) (by omega : 0<b)
      unfold t
      omega
    have h2 : k+b*t < m+b := by
      have := Nat.mul_div_le (m+b-1-k) b
      unfold t
      omega
    obtain ⟨z,hz,hpos,hz',hd⟩ := ih (by omega) t
    refine ⟨k+b*z,by have := Nat.mul_le_mul_left b hz; omega,by positivity,?_,?_⟩
    · have := Nat.mul_le_mul_left b (show z+1 ≤ t+2*b^k by omega)
      rw [mul_add, mul_add, mul_one] at this
      rw [pow_succ',mul_left_comm 2 b]
      omega
    · rw [Nat.digits_add b hb _ _ (by omega) (.inr (by omega))]
      intro d h
      exact List.mem_cons.mpr (if he : d=k then .inl he else .inr (hd d (by omega)))

open Polynomial Finset
/-- In a run built from translates of any integer polynomial, not all
digit-disjoint factorizations can use a monic linear factor. -/
theorem rootBound (b L : ℕ) (hb : 1 < b) (P : Polynomial ℤ) (T : ℤ)
    (x y : ℕ → ℕ)
    (hr : ∀ i < L, P.eval (T - x i) = -(i:ℤ))
    (hg : ∀ i < L, 1 < y i ∧ List.Disjoint (Nat.digits b (x i)) (Nat.digits b (y i))) :
    L < 2*b^b := by
  by_contra! h
  have h0 : 0 < 2*b^b := by positivity
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range L) x
    (show (range L).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  have hj' := mem_range.mp hj
  have hinj : Set.InjOn x ↑(range L) := by
    intro i hi t ht he
    have hi' := hr i (mem_range.mp hi)
    rw [he, hr t (mem_range.mp ht)] at hi'
    omega
  have sub : (range L).image x ⊆ Ico (x j) (x j+L) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hi' := mem_range.mp hi
    refine mem_Ico.mpr ⟨hmin i hi,?_⟩
    by_cases he : i = j
    · subst i; omega
    have hd := Polynomial.sub_dvd_eval_sub (T-x i) (T-x j) P
    rw [hr i hi',hr j hj'] at hd
    have := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
    omega
  have he := eq_of_subset_of_card_le sub (by
    rw [Nat.card_Ico,card_image_of_injOn hinj,card_range]; omega)
  obtain ⟨z,hz,_,hlt,hall⟩ := fullDigits hb b le_rfl (x j)
  have hz' : z ∈ (range L).image x := he.symm ▸ (mem_Ico.mpr ⟨hz,by omega⟩ : z ∈ Ico (x j) (x j+L))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  obtain ⟨hy,hd⟩ := hg i (mem_range.mp hi)
  obtain ⟨d,hmem⟩ := List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.mpr
    (show y i ≠ 0 by omega) : Nat.digits b (y i) ≠ [])
  exact List.disjoint_left.mp hd (hall d (Nat.digits_lt_base hb hmem)) hmem
#print axioms rootBound
end Cute
