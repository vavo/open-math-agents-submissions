import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace Axis

def h (x : ℤ) := (x+1)*(x+4)
def k (x : ℤ) := (x+2)*(x+3)
def l (x : ℤ) := 3*(x+4)^2*(x+3)^2-2*(x+4)^2*(x+3)*(x+2)
def m (x : ℤ) := l x-12*(x+4)^2+6*(x+4)*(x+3)
def two (i r : ℤ) := h i + h r + k (r-i)
def four (i r : ℤ) := m i + l (r-i) + 3*h i*k (r-i) + 3*h r*(h i+k (r-i)) -
    if i = 2 then 6*(r+2)*(r+1) else 0

lemma small_mul {a b : ℤ} (ha : 1 ≤ a) (hb : b ≠ 0)
    (h₁ : -1 ≤ a*b) (h₂ : a*b ≤ 1) : a=1 ∧ (b=1 ∨ b= -1) := by
  by_cases e : a=1
  · subst a; rw [one_mul] at h₁ h₂; omega
  have : 2 ≤ a := by omega
  rcases lt_or_gt_of_ne hb with h|h
  · nlinarith [show b ≤ -1 by omega]
  · nlinarith [show 1 ≤ b by omega]

theorem no_cancel {p q r a b c d : ℤ}
    (hp : 2 ≤ p) (hpq : p < q) (hqr : q < r) (hr : 11 ≤ r)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) (hab : a*b=0)
    (e₁ : (q-p)*(r-p-q)+a=0)
    (e₂ : four p r-four q r + 6*a*two r (r+1) +
      12*b*((q-p)*(r+1-p-q)) + 12*(c*(1+b)+d*a)=0) : False := by
  by_cases he : r-p-q=0
  · obtain rfl : r=p+q := by omega
    have : a=0 := by rw [show p+q-p-q=0 by ring,mul_zero] at e₁; omega
    subst a
    unfold four at e₂
    rw [if_neg (show q ≠ 2 by omega)] at e₂
    by_cases e : p=2
    · rw [if_pos e] at e₂
      subst p
      rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with h|h|h <;>
        subst b <;> unfold two m l h k at e₂ <;> nlinarith
    · rw [if_neg e] at e₂
      rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with h|h|h <;>
        subst b <;> unfold two m l h k at e₂ <;> nlinarith
  · have hx := small_mul (a:=q-p) (b:=r-p-q) (by omega) he (by omega) (by omega)
    have ea : a≠0 := by
      intro e
      rw [e,add_zero] at e₁
      exact he ((mul_eq_zero.mp e₁).resolve_left (by omega))
    have eb := (mul_eq_zero.mp hab).resolve_left ea
    subst b
    obtain rfl : q=p+1 := by omega
    have hp' : 3 ≤ p := by omega
    unfold four at e₂
    rw [if_neg (by omega), if_neg (by omega)] at e₂
    rcases hx.2 with hr'|hr'
    · rw [hr',mul_one] at e₁
      obtain rfl : a= -1 := by omega
      obtain rfl : r=2*p+2 := by omega
      unfold two m l h k at e₂
      nlinarith
    · rw [hr'] at e₁
      obtain rfl : a=1 := by nlinarith
      obtain rfl : r=2*p := by omega
      unfold two m l h k at e₂
      nlinarith

#print axioms no_cancel

theorem first_axis {q r a : ℤ} (h : 1 < q) (h' : q < r) (hr : 11 ≤ r)
    (ha : -1 ≤ a ∧ a ≤ 1)
    (e : (q-1)*(r-1-q)-(r+1)+a=0) : False := by
  have he : (q-2)*(r-q-2)=4-a := by nlinarith
  have h₁ : 1 ≤ q-2 := by
    by_contra hn
    have : q-2=0 := by omega
    rw [this,zero_mul] at he; omega
  have h₂ : 1 ≤ r-q-2 := by
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q-2 by omega) (show r-q-2 ≤ 0 by omega)]
  nlinarith [mul_nonneg (show 0 ≤ q-2-1 by omega) (show 0 ≤ r-q-2-1 by omega)]

#print axioms first_axis
end Axis
