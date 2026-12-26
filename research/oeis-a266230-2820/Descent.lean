import Quartic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

namespace Sun
open Polynomial

-- At any point admitting weighted division by d, the slope has a fourth power divisor.
theorem slope (x y z : ℤ[X]) (m k t d : ℤ)
    (h : C m + C k * X + x^2 = y^3 + z^3)
    (hx : d^3 ∣ x.eval t) (hy : d^2 ∣ y.eval t) (hz : d^2 ∣ z.eval t) :
    d ∣ (derivative x).eval t ∧ d^4 ∣ k := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  have first := congrArg (derivative (R := ℤ)) h
  simp only [map_add, derivative_C, derivative_C_mul, derivative_X, derivative_pow,
    Nat.reduceSub, pow_one, mul_one, zero_add] at first
  have second := congrArg (derivative (R := ℤ)) first
  have h1 := congrArg (eval t) first
  have h2 := congrArg (eval t) second
  simp [derivative_mul, derivative_pow, ha, hb, hc] at h2
  simp [ha,hb,hc] at h1
  have dd : d ∣ (derivative x).eval t := by
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    have even2 (p : ℤ[X]) : ∃ u : ℤ, eval t (derivative (derivative p)) = 2*u := by
      change ∃ u : ℤ, eval t (derivative^[2] p) = 2*u
      rw [iterate_derivative_eq_factorial_smul_sum, eval_smul, nsmul_eq_mul]
      rw [show ((Nat.factorial 2 : ℕ) : ℤ) = 2 by decide]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := even2 y
    obtain ⟨w,hw⟩ := even2 z
    rw [hv,hw] at h2
    refine ⟨3*b*(eval t (derivative y))^2+3*d^2*b^2*v+
        3*c*(eval t (derivative z))^2+3*d^2*c^2*w-
        d*a*eval t (derivative (derivative x)), ?_⟩
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination h2
  obtain ⟨u,hu⟩ := dd
  refine ⟨⟨u,hu⟩,3*b^2*eval t (derivative y)+3*c^2*eval t (derivative z)-2*a*u,?_⟩
  rw [hu] at h1
  linear_combination h1
#print axioms slope
end Sun
