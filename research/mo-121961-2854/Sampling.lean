import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace Cover
open Finset
variable {α ι : Type}

/-- Centered indicators for sampling without replacement have nonpositive
off-diagonal inner products. Bound the variance for any set of marked positions. -/
theorem marked (I : Finset ι) (W : Finset α) (v : α → ι → ℝ) (cap : ℝ)
    (diag : ∀ x ∈ W, ∑ i ∈ I, v x i * v x i ≤ cap)
    (off : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∑ i ∈ I, v x i * v y i ≤ 0) :
    ∑ i ∈ I, (∑ x ∈ W, v x i) ^ 2 ≤ W.card * cap := by
  classical
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  have bound : ∀ x ∈ W, ∑ i ∈ I, ∑ y ∈ W, v x i * v y i ≤ cap := by
    intro x hx
    rw [sum_comm, ← add_sum_erase W _ hx]
    refine (add_le_add (diag x hx) (sum_nonpos ?_)).trans (add_zero cap).le
    intro y hy
    exact off x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  simpa using sum_le_sum bound

/-- Compare the mass at the winner with the mass on its deleted parent.
One summand for every pair consisting of a block and a d-subset of it. -/
theorem winner (I : Finset ι) (f w j : ι → ℝ) (cap : ℝ)
    (flag : ∀ i ∈ I, f i ^ 2 = f i)
    (variance : ∑ i ∈ I, (w i - j i) ^ 2 ≤ cap) :
    ((∑ i ∈ I, f i * w i) - ∑ i ∈ I, f i * j i) ^ 2 ≤ (∑ i ∈ I, f i) * cap := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have h : (∑ i ∈ I, f i ^ 2) = ∑ i ∈ I, f i := sum_congr rfl flag
  refine (sum_mul_sq_le_sq_mul_sq I f (fun i => w i - j i)).trans ?_
  rw [← h]
  exact mul_le_mul_of_nonneg_left variance (sum_nonneg fun i _ => sq_nonneg _)

#print axioms marked
#print axioms winner
end Cover
