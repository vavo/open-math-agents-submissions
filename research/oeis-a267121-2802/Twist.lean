import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring

namespace ProductTwist

theorem common {a b : ℕ} (ha : 0 < a) :
    IsSquare (a*b) ↔ ∃ q u v : ℕ, Squarefree q ∧ a = q*u^2 ∧ b = q*v^2 := by
  constructor
  · rintro ⟨k, hk⟩
    let g := a.gcd b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
    have ga : g ∣ a := Nat.gcd_dvd_left a b
    have gb : g ∣ b := Nat.gcd_dvd_right a b
    have gk : g ∣ k := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [sq, sq, ← hk]
      exact Nat.mul_dvd_mul ga gb
    have h : (a/g)*(b/g) = (k/g)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg)
      calc
        _ = (g*(a/g))*(g*(b/g)) := by ring
        _ = (g*(k/g))*(g*(k/g)) := by
          rw [Nat.mul_div_cancel' ga, Nat.mul_div_cancel' gb, Nat.mul_div_cancel' gk, hk]
        _ = _ := by ring
    have cop : Nat.Coprime (a/g) (b/g) := Nat.coprime_div_gcd_div_gcd hg
    obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (a/g) (b/g)) from
      Nat.isUnit_iff.mpr cop) h
    rw [mul_comm] at h
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (b/g) (a/g)) from
      Nat.isUnit_iff.mpr cop.symm) h
    obtain ⟨q,r,hr,hq⟩ := Nat.sq_mul_squarefree g
    refine ⟨q,r*s,r*t,hq,?_,?_⟩
    · calc
        a = g*(a/g) := (Nat.mul_div_cancel' ga).symm
        _ = _ := by rw [hs, ← hr]; ring
    · calc
        b = g*(b/g) := (Nat.mul_div_cancel' gb).symm
        _ = _ := by rw [ht, ← hr]; ring
  · rintro ⟨q,u,v,_,rfl,rfl⟩
    exact ⟨q*u*v, by ring⟩

end ProductTwist
