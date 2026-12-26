import Two

open Pell Pell.Solution₁
namespace PellBarrier

theorem negFund {b t : ℤ} (hb : 1 < b) (ht : 0 < t) :
    IsFundamental (-(unitSol (-b) t)⁻¹) := by
  have hb' : 0 < b := by omega
  have ht' : 1 ≤ t := by omega
  have hbt : 1 < b*t := lt_of_lt_of_le hb (le_mul_of_one_le_right hb'.le ht')
  have hD : disc (-b) t = (b*t)^2 - b := by unfold disc; ring
  have hd : 0 < disc (-b) t := by
    rw [hD]
    have := le_mul_of_one_le_right hb'.le ht'
    nlinarith
  refine ⟨?_,?_,?_⟩
  · change 1 < -(2*(-b)*t^2+1)
    nlinarith [le_mul_of_one_le_right hb'.le (show 1 ≤ t^2 by nlinarith)]
  · change 0 < - -(2*t)
    omega
  intro v hv
  have y : 0 < |v.y| := by
    apply abs_pos.mpr
    intro hy
    have e := v.prop_x
    rw [hy] at e
    nlinarith
  have x : v.x < b*t*|v.y| := by
    by_contra! bad
    have e := pow_le_pow_left₀ (show 0 ≤ b*t*|v.y| by
      have := mul_pos (mul_pos hb' ht) y; omega) bad 2
    rw [mul_pow, sq_abs, v.prop_x] at e
    simp only [hD] at e
    have hy1 : 1 ≤ v.y^2 := by nlinarith [sq_abs v.y]
    nlinarith [le_mul_of_one_le_right hb'.le hy1]
  have bound : 2*t ≤ |v.y| := by
    by_contra! bad
    have e := pow_le_pow_left₀ (show 0 ≤ v.x by omega)
      (show v.x ≤ b*t*|v.y|-1 by omega) 2
    rw [v.prop_x, ← sq_abs v.y] at e
    simp only [hD] at e
    have bad2 := mul_pos (mul_pos hb' y) (sub_pos.mpr bad)
    ring_nf at e bad2
    linarith only [e,bad2]
  let w := -(unitSol (-b) t)⁻¹
  have hw : w.y = 2*t := by simp [w,unitSol]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (by decide) ht).le bound 2) hd.le
  rw [sq_abs,← hw] at e
  have sw : w.x^2 ≤ v.x^2 := by rw [w.prop_x,v.prop_x];exact add_le_add_right e _
  exact le_of_sq_le_sq sw (by omega)

theorem negativeBlock {m b v : ℤ} (hb : 1 < b) (hm : 0 < m) (hv : 0 < v)
    (hd : m*b ∣ v) : Block m (-b+v^2) := by
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := pos_of_mul_pos_right (hw ▸ hv : 0 < m*b*w) (mul_pos hm (by omega : 0 < b)).le
  let t := m*w
  have ht : 0 < t := mul_pos hm hw0
  intro x y h
  rw [show -b+v^2=disc (-b) t by unfold disc t; rw [hw]; ring] at h
  let u := unitSol (-b) t
  have H : ∀ n : ℤ, t ∣ (u ^ n).x - 1 ∧ t ∣ (u ^ n).y := by
    intro n
    cases n with
    | ofNat k => simpa [u] using powCongr (-b) t k
    | negSucc k => simpa [u,zpow_negSucc] using powCongr (-b) t (k+1)
  have div : m ∣ t := dvd_mul_right _ _
  have signs (a : Solution₁ (disc (-b) t)) (k : ℤ)
      (ha : a = u^k ∨ a = -(u^k)) :
      (m ∣ a.x-1 ∨ m ∣ a.x+1) ∧ m ∣ a.y := by
    have hx := dvd_trans div (H k).1
    have hy := dvd_trans div (H k).2
    rcases ha with rfl|rfl
    · exact ⟨Or.inl hx,hy⟩
    · rw [x_neg,y_neg,show -(u ^ k).x+1 = -((u ^ k).x-1) by ring]
      exact ⟨Or.inr (dvd_neg.mpr hx),dvd_neg.mpr hy⟩
  obtain ⟨n,hn⟩ := (negFund hb ht).eq_zpow_or_neg_zpow (mk x y h)
  apply signs (mk x y h) (-n)
  change mk x y h = (-u⁻¹)^n ∨ mk x y h = -((-u⁻¹)^n) at hn
  rw [zpow_neg]
  rcases Int.even_or_odd n with he|ho
  · simpa [he.neg_zpow,inv_zpow] using hn
  · rw [ho.neg_zpow,inv_zpow,neg_neg] at hn
    exact hn.symm

#print axioms negativeBlock
end PellBarrier
