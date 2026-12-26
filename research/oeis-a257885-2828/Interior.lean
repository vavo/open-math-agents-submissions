import Holes
open Finset OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1
namespace Signed
variable (a d : ℤ)

theorem interior (m : ℕ) (b : ℤ) (hb : 0 ≤ b) (big : 8*b^2 < (m:ℤ))
    (lo : 5*(m:ℤ) ≤ 4*(d+x a d (2*m)-a)) (hi : 4*(d+x a d (2*m)-a) ≤ 7*(m:ℤ))
    (band : ∀ i ≤ 2*m, -(m:ℤ)-b ≤ y a d i ∧ y a d i ≤ (m:ℤ)+b) :
    ∃ t : ℤ, b < t ∧ t < (m:ℤ)-b ∧
      ((∀ j ≤ 2*m, y a d j ≠ t) ∨ (∀ j ≤ 2*m, y a d j ≠ -t)) := by
  by_contra! full
  have fp : ∀ i : ℤ, b < i → i < (m:ℤ)-b → i ∈ P a d (2*m) := by
    intro i left right
    obtain ⟨k,hk,eq⟩ := (full i left right).1
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,eq⟩
  have fq : ∀ i : ℤ, b < i → i < (m:ℤ)-b → i ∈ Q a d (2*m) := by
    intro i left right
    obtain ⟨k,hk,eq⟩ := (full i left right).2
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
      by omega⟩,?_⟩
    rw [mem_singleton];omega
  obtain ⟨p,hp⟩ := holes _ _ _ (by omega) hb (by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    obtain ⟨hj',pos⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨pos,(band j (Nat.le_of_lt_succ (mem_range.mp hj'))).2⟩) fp
  obtain ⟨q,hq⟩ := holes _ _ _ (by omega) hb (by
    intro i hi'
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    obtain ⟨hj',neg⟩ := mem_filter.mp hj
    have := (band j (Nat.le_of_lt_succ (mem_range.mp hj'))).1
    rw [mem_singleton] at ne
    rw [mem_Icc];omega) fq
  have count := countPQ a d (2*m)
  have cnt : 2*(m:ℤ) ≤ ((P a d (2*m)).card:ℤ)+(Q a d (2*m)).card := by omega
  have h := mul_le_mul_of_nonneg_right cnt hb
  have e := balance a d (2*m)
  apply pin _ _ _ (q-p) big lo hi <;> linarith only [hp.1,hp.2,hq.1,hq.2,h,e]
#print axioms interior
end Signed
