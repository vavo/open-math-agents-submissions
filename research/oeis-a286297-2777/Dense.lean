import Duration
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace OMA.GreedyQueens
open Finset

/-- At slope one, keep the three squared terms with integral weights.
e is the diagonal error, z the rank displacement, and u,v the errors of
the two sorted images. -/
theorem split_sq (e z u v : ℤ) :
    6*(z^2-2*e*z) - 18*z^2 + 3*((e+z)^2-u^2) + 2*((e+2*z)^2-v^2) =
      6*e^2-(e-z)^2-3*u^2-2*v^2 := by ring

/-- Algebraic consequence of the compressed slot inequality. B is the
sum of squared diagonal errors. R is the duration covered by lower colors.
S bounds the slots paid by R using the absolute errors of both endpoints. -/
theorem dense_bound {N : ℕ} (f : Fin N → ℤ) (k R B : ℤ)
    (lower : R ≤ k * ∑ i, |f i|)
    (slots : (∑ i, (f i)^2) ≤ 12*R + 6*B) :
    (∑ i, (f i)^2) ≤ 144*k^2*N + 12*B := by
  have aux : ∀ i, 24*k*|f i| ≤ (f i)^2+144*k^2 := by
    intro i
    rcases le_total (f i) 0 with h | h
    · rw [abs_of_nonpos h]
      nlinarith [sq_nonneg (f i + 12*k)]
    · rw [abs_of_nonneg h]
      nlinarith [sq_nonneg (f i - 12*k)]
  have h := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith
#print axioms dense_bound
end OMA.GreedyQueens
