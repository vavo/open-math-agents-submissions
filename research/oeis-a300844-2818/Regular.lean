import Mathlib.Data.Nat.Prime.Int
import Cone
namespace Shared

lemma div5 (x : ℤ) (h : 5 ∣ x^2) : 5 ∣ x :=
  (show Prime (5 : ℤ) from Nat.prime_iff_prime_int.mp (show Nat.Prime 5 by decide)).dvd_of_dvd_pow h

lemma non_square (c : ℤ) (hc : ¬ 5 ∣ c) (x y : ℤ) (hy : y ≠ 0) :
    x^2 ≠ 5*c*y^2 := by
  intro h
  have u : 5 ∣ x^2 := by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨z,hz⟩ := div5 x u
  have v : c*y^2=5*z^2 := by rw [hz] at h;nlinarith
  have dv : 5 ∣ c*y^2 := by rw [v];exact dvd_mul_right ..
  obtain ⟨w,hw⟩ := div5 y (((show Prime (5:ℤ) from Nat.prime_iff_prime_int.mp (show Nat.Prime 5 by decide)).dvd_or_dvd dv).resolve_left hc)
  rw [hw] at v
  exact non_square c hc z w (by omega) (by nlinarith)
termination_by y.natAbs
decreasing_by omega

theorem regular (a b d : ℤ) (h : b^2-a^2=64*d^2) (hd : d ≠ 0) :
    a^2-441*d^2 ≠ 0 ∧ (a*b)^2-(a^2-441*d^2)*(b^2-784*d^2) ≠ 0 := by
  constructor
  · intro h'
    apply non_square 101 (by decide) b d hd
    nlinarith
  · rw [discriminant a b d h]
    apply mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hd))
    intro e
    apply non_square 1296 (by decide) (5*a) d hd
    nlinarith
#print axioms regular
end Shared
