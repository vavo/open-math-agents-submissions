import Barrier
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Pell Pell.Solution₁
namespace PellBarrier

def Block (m D : ℤ) : Prop :=
  ∀ x y : ℤ, x^2-D*y^2=1 → (m ∣ x-1 ∨ m ∣ x+1) ∧ m ∣ y

theorem blockAt {m b v : ℤ} (hb : 0 < b) (hm : 0 < m) (hv : 0 < v)
    (hd : m*b ∣ v) : Block m (b+v^2) := by
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := pos_of_mul_pos_right (hw ▸ hv : 0 < m*b*w) (mul_pos hm hb).le
  intro x y h
  rw [show b+v^2=disc b (m*w) by unfold disc; rw [hw]; ring] at h
  have H := allCongr hb (mul_pos hm hw0) (mk x y h)
  simp only [x_mk,y_mk] at H
  have d : m ∣ m*w := dvd_mul_right _ _
  exact ⟨H.1.imp (dvd_trans d) (dvd_trans d),dvd_trans d H.2⟩

theorem inflate {d M : ℤ} (hd : ¬ IsSquare d) (hm : 0 < M) :
    ¬ IsSquare (d*M^2) := by
  rw [isSquare_iff_exists_sq] at hd ⊢
  rintro ⟨z,hz⟩
  have h : M^2 ∣ z^2 := hz ▸ dvd_mul_left _ _
  obtain ⟨x,hx⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h
  apply hd
  refine ⟨x,mul_right_cancel₀ (pow_ne_zero 2 hm.ne') ?_⟩
  rw [hz,hx]
  ring

def lin (p u c n : ℤ) : ℤ := p*u^2*n+c

theorem simultaneous {I J : Type} [Fintype I] [Fintype J]
    (p q m r : ℤ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m)
    (hpq : ¬ IsSquare (p*q)) (u c : I → ℤ) (v d : J → ℤ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hc : ∀ i, 0 < lin p (u i) (c i) r)
    (hd : ∀ j, 0 < lin q (v j) (d j) r) :
    ∃ n, r < n ∧ m ∣ n-r ∧
      (∀ i, Block m (lin p (u i) (c i) n)) ∧
      (∀ j, Block m (lin q (v j) (d j) n)) := by
  let L := m * ∏ i, lin p (u i) (c i) r
  have lpos : 0 < L := mul_pos hm (Finset.prod_pos fun i _ => hc i)
  let R := r+p*L^2
  have hR (j : J) : 0 < lin q (v j) (d j) R := by
    have h := hd j
    unfold lin at h ⊢
    unfold R
    nlinarith only [h,mul_pos (mul_pos hq (sq_pos_of_pos (hv j))) (mul_pos hp (sq_pos_of_pos lpos))]
  let M := m * ∏ j, lin q (v j) (d j) R
  have mpos : 0 < M := mul_pos hm (Finset.prod_pos fun j _ => hR j)
  obtain ⟨a,ha,hy⟩ := exists_pos_of_not_isSquare
    (mul_pos (mul_pos hp hq) (sq_pos_of_pos mpos)) (inflate hpq mpos)
  have hx : 0 < a.x := by omega
  let n := r+p*(L*a.x)^2
  refine ⟨n,lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_pos (mul_pos lpos hx))),?_,?_,?_⟩
  · unfold n
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (show m ∣ L from dvd_mul_right _ _) _) (by decide : 2 ≠ 0)) _
  · intro i
    rw [show lin p (u i) (c i) n = lin p (u i) (c i) r + (L*(p*u i*a.x))^2 by
      unfold lin n; ring]
    apply blockAt (hc i) hm (mul_pos lpos (mul_pos (mul_pos hp (hu i)) hx))
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left m (Finset.dvd_prod_of_mem
      (fun j => lin p (u j) (c j) r) (Finset.mem_univ i))) _
  · intro j
    rw [show lin q (v j) (d j) n = lin q (v j) (d j) R + (M*(p*q*v j*L*a.y))^2 by
      unfold lin n R; rw [mul_pow L a.x, a.prop_x]; ring]
    apply blockAt (hR j) hm (mul_pos mpos (mul_pos (mul_pos (mul_pos (mul_pos hp hq) (hv j)) lpos) hy))
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left m (Finset.dvd_prod_of_mem
      (fun i => lin q (v i) (d i) R) (Finset.mem_univ j))) _

#print axioms simultaneous
end PellBarrier
