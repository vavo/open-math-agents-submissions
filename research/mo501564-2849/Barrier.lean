import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Pell Pell.Solution₁
namespace PellBarrier

def disc (b t : ℤ) := (b*t)^2 + b

def unitSol (b t : ℤ) : Solution₁ (disc b t) :=
  mk (2*b*t^2+1) (2*t) (by unfold disc; ring)

theorem fundamental {b t : ℤ} (hb : 0 < b) (ht : 0 < t) :
    IsFundamental (unitSol b t) := by
  have H : 0 < b*t := mul_pos hb ht
  have hd : 0 < disc b t := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  refine ⟨?_,?_,?_⟩
  · change 1 < 2*b*t^2+1
    nlinarith [mul_pos hb (sq_pos_of_pos ht)]
  · change 0 < 2*t
    omega
  intro v hv
  have y : 0 < |v.y| := by
    apply abs_pos.mpr
    intro hy
    have e := v.prop_x
    rw [hy] at e
    nlinarith
  have x : b*t*|v.y| < v.x := by
    by_contra! bad
    have e := pow_le_pow_left₀ (show 0 ≤ v.x by omega) bad 2
    rw [mul_pow, sq_abs, v.prop_x] at e
    unfold disc at e
    nlinarith [mul_nonneg hb.le (sq_nonneg v.y)]
  have bound : 2*t ≤ |v.y| := by
    by_contra! bad
    have e := pow_le_pow_left₀ (show 0 ≤ b*t*|v.y|+1 by
      have := mul_pos H y; omega) (show b*t*|v.y|+1 ≤ v.x by omega) 2
    rw [v.prop_x, ← sq_abs v.y] at e
    unfold disc at e
    have bad2 := mul_pos (mul_pos hb y) (sub_pos.mpr bad)
    ring_nf at e bad2
    exact (not_lt_of_ge (le_of_add_le_add_left (le_of_add_le_add_right e))) (sub_pos.mp bad2)
  change 2*b*t^2+1 ≤ v.x
  nlinarith [mul_le_mul_of_nonneg_left bound H.le]

theorem powCongr (b t : ℤ) (n : ℕ) :
    t ∣ (unitSol b t ^ n).x - 1 ∧ t ∣ (unitSol b t ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,x_mul,y_mul]
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := ih
    rw [show (unitSol b t ^ n).x = 1+t*k by omega,hl]
    unfold unitSol
    simp only [x_mk,y_mk]
    exact ⟨⟨k*(2*b*t^2+1)+2*b*t+disc b t*l*2*t,by ring⟩,
      ⟨2*(1+t*k)+l*(2*b*t^2+1),by ring⟩⟩

theorem allCongr {b t : ℤ} (hb : 0 < b) (ht : 0 < t)
    (u : Solution₁ (disc b t)) :
    (t ∣ u.x - 1 ∨ t ∣ u.x + 1) ∧ t ∣ u.y := by
  have h : ∀ n : ℤ, t ∣ (unitSol b t ^ n).x - 1 ∧ t ∣ (unitSol b t ^ n).y := by
    intro n
    cases n with
    | ofNat k => simpa using powCongr b t k
    | negSucc k => simpa [zpow_negSucc] using powCongr b t (k+1)
  obtain ⟨n,rfl|rfl⟩ := (fundamental hb ht).eq_zpow_or_neg_zpow u
  · exact ⟨Or.inl (h n).1,(h n).2⟩
  · rw [x_neg,y_neg,show -(unitSol b t ^ n).x+1 = -((unitSol b t ^ n).x-1) by ring]
    exact ⟨Or.inr (dvd_neg.mpr (h n).1),dvd_neg.mpr (h n).2⟩

theorem forceAt (a c r m : ℤ) (ha : 0 < a) (hb : 0 < a*r+c) (hm : 0 < m) :
    ∃ n : ℤ, r < n ∧ m ∣ n-r ∧ ∀ x y : ℤ, x^2-(a*n+c)*y^2=1 →
      (m ∣ x-1 ∨ m ∣ x+1) ∧ m ∣ y := by
  let b := a*r+c
  let n := r + a*(b*m)^2
  have h : 0 < b*m := mul_pos hb hm
  refine ⟨n,lt_add_of_pos_right _ (mul_pos ha (sq_pos_of_pos h)),
    ⟨a*b^2*m,by unfold n;ring⟩,?_⟩
  intro x y he
  rw [show a*n+c=disc b (a*m) by unfold n b disc; ring] at he
  have H := allCongr hb (mul_pos ha hm) (mk x y he)
  simp only [x_mk,y_mk] at H
  have d : m ∣ a*m := dvd_mul_left _ _
  exact ⟨H.1.imp (dvd_trans d) (dvd_trans d),dvd_trans d H.2⟩

#print axioms forceAt
end PellBarrier
