import Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Cute

lemma consecutive {n m : ℕ} {y : ℚ} (hy : 1 ≤ y) (he : ((m:ℚ)-n)*y=1) :
    m = n+1 := by
  have h1 : (n : ℚ) < m := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith : 0 ≤ y)
    linarith
  have h2 : (m : ℚ)-n ≤ 1 := calc
    _ = ((m:ℚ)-n)*1 := by ring
    _ ≤ ((m:ℚ)-n)*y := mul_le_mul_of_nonneg_left hy (by linarith)
    _ = 1 := he
  have h3 : (m:ℚ) ≤ n+1 := by linarith
  have : n < m := by exact_mod_cast h1
  have : m ≤ n+1 := by exact_mod_cast h3
  omega

theorem commonSlope (b L : ℕ) (hb : 1 < b) (P : ℚ → ℚ) (A T : ℚ) (ha : 0 < A)
    (x y : ℕ → ℕ) (Q : ℕ → ℚ → ℚ)
    (hr : ∀ i < L, (x i : ℚ) ≤ A*T)
    (hp : ∀ i < L, ∀ t : ℚ, 0 ≤ t →
      P t + i = (A*(t-T)+x i)*Q i t ∧ 1 ≤ Q i t)
    (hg : ∀ i < L, 1 < y i ∧ List.Disjoint (Nat.digits b (x i)) (Nat.digits b (y i))) :
    L < 2*b^b := by
  have step (i : ℕ) (hi : i+1 < L) : x (i+1) = x i + 1 := by
    let t := (A*T-x i)/A
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hr i (by omega))) ha.le
    have he : A*(t-T)+x i=0 := by unfold t; field_simp; ring
    have e1 := (hp i (by omega) t ht).1
    rw [he,zero_mul] at e1
    obtain ⟨e2,h⟩ := hp (i+1) hi t ht
    rw [show A*(t-T)+(x (i+1):ℚ)=(x (i+1):ℚ)-x i by linarith] at e2
    push_cast at e2
    exact consecutive h (by linarith)
  have eq (i : ℕ) (hi : i<L) : x i = x 0+i := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i hi, ih (by omega)];omega
  by_contra! h
  obtain ⟨z,hz,_,hlt,hall⟩ := fullDigits hb b le_rfl (x 0)
  let j := z-x 0
  have hj : j<L := by unfold j; omega
  obtain ⟨hy,hd⟩ := hg j hj
  rw [eq j hj,show x 0+j=z by unfold j;omega] at hd
  obtain ⟨d,hmem⟩ := List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.mpr
    (show y j ≠ 0 by omega) : Nat.digits b (y j) ≠ [])
  exact List.disjoint_left.mp hd (hall d (Nat.digits_lt_base hb hmem)) hmem
#print axioms commonSlope
end Cute

namespace Cute
/-- Evaluate the second translate at a positive zero of the first linear
factor. This rules out even a pair if the cofactor stays above one. -/
lemma commonStrict (P Q R : ℚ → ℚ) (a : ℚ) (ha : 0<a) (u v : ℕ) (hu : 0<u)
    (hp : ∀ t : ℚ, 0 < t → P t = (a*t-u)*Q t ∧ P t+1 = (a*t-v)*R t ∧ 1 < R t) :
    False := by
  let t := (u:ℚ)/a
  have ht : 0<t := by unfold t; positivity
  have he : a*t=u := by unfold t;field_simp
  obtain ⟨h₁,h₂,h₃⟩ := hp t ht
  rw [he, sub_self, zero_mul] at h₁
  rw [h₁,zero_add,he] at h₂
  have he' := consecutive h₃.le h₂.symm
  rw [he'] at h₂
  push_cast at h₂
  linarith
#print axioms commonStrict
end Cute
