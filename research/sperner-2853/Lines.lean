import Incidence
namespace Cross
open Finset

theorem line_gain {z p : ℚ} (hz : 2 < z) (m : ℕ)
    (h0 : m = 0 → p = 2) (h1 : m = 1 → p = z) (hn : 0 ≤ p) :
    (z-2)*m - (z-1)*m*((m:ℚ)-1) ≤ p-2 := by
  rcases m with _|m
  · simp [h0 rfl]
  rcases m with _|m
  · simp [h1 rfl]
  push_cast
  have t : (0:ℚ) ≤ m := Nat.cast_nonneg m
  have nonneg := mul_nonneg t (show (0:ℚ) ≤ (z-1)*m+2*z-1 by
    have := mul_nonneg (show (0:ℚ) ≤ z-1 by linarith) t
    linarith)
  linarith

variable {α : Type} [DecidableEq α]

theorem incidence (D L : Finset α) :
    ∑ x ∈ D, (if x ∈ L then (1:ℚ) else 0) = (↑(D ∩ L).card : ℚ) := by
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]

theorem gain_bound (lines : Finset (Finset α)) (D : Finset α)
    (z d : ℚ) (hz : 2 < z)
    (deg : ∀ x ∈ D, ∑ L ∈ lines, (if x ∈ L then (1:ℚ) else 0) = d)
    (pair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      ∑ L ∈ lines, (if x ∈ L ∧ y ∈ L then (1:ℚ) else 0) = 1)
    (p : Finset α → ℚ)
    (h0 : ∀ L ∈ lines, (D ∩ L).card = 0 → p L = 2)
    (h1 : ∀ L ∈ lines, (D ∩ L).card = 1 → p L = z)
    (hn : ∀ L ∈ lines, 0 ≤ p L) :
    (D.card : ℚ)*((z-2)*d - (z-1)*((D.card : ℚ)-1)) ≤ ∑ L ∈ lines, (p L-2) := by
  have row : ∀ x ∈ D, ∑ L ∈ lines, (if x ∈ L then ((D ∩ L).card : ℚ) else 0)
      = d + ((D.card : ℚ)-1) := by
    intro x hx
    have s := local_total lines id (fun _ => 1) D x
    simp only [id_eq, mul_one] at s
    rw [← s, ← add_sum_erase D _ hx]
    have first : shared lines id (fun _ => 1) x x = d := by
      simpa [shared] using deg x hx
    rw [first]
    congr 1
    have eq : ∀ y ∈ D.erase x, shared lines id (fun _ => 1) x y = 1 := by
      intro y hy
      exact pair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hx,
      Nat.cast_sub (card_pos.mpr ⟨x,hx⟩), Nat.cast_one]
  have one : ∑ L ∈ lines, ((D ∩ L).card : ℚ) = (D.card : ℚ)*d := by
    simp_rw [← incidence D]
    rw [sum_comm, sum_congr rfl deg, sum_const, nsmul_eq_mul]
  have two : ∑ L ∈ lines, ((D ∩ L).card : ℚ)*((D ∩ L).card : ℚ) =
      (D.card : ℚ)*(d+((D.card:ℚ)-1)) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl row, sum_comm]
    apply sum_congr rfl
    intro L _
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  refine le_trans ?_ (sum_le_sum fun L h => line_gain hz _ (h0 L h) (h1 L h) (hn L h))
  simp_rw [mul_assoc, mul_sub, mul_one, sum_sub_distrib, ← mul_sum]
  linarith [congrArg (fun v => (z-2)*v) one, congrArg (fun v => (z-1)*v) one,
    congrArg (fun v => (z-1)*v) two]

#print axioms gain_bound
end Cross
