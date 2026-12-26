import Window
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real

theorem many_primes {N : ℕ} (h : 100 ≤ N) :
    N + 50 < ((Nat.primesLE (N^3)) \ Nat.primesLE N).card := by
  have a : (100 : ℝ) ≤ N := by exact_mod_cast h
  have b : (1 : ℝ) < N := by linarith
  have c : 1 < (N:ℝ)^3 := one_lt_pow₀ b (by decide)
  have lb : (1 : ℝ)/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have l : log ((N:ℝ)^3) ≤ 3*N := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<N)]
  have ll : log ((N:ℝ)^3 + 1) ≤ 6*N := by
    have d : (N:ℝ)^3 + 1 ≤ 2*(N:ℝ)^3 := by linarith
    apply (Real.log_le_log (by linarith) d).trans
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pp := Chebyshev.pi_ge (N^3)
  push_cast at pp
  have big : 2*(N:ℝ)+51 < Nat.primeCounting (N^3) := by
    apply lt_of_lt_of_le _ pp
    rw [lt_div_iff₀ (Real.log_pos c)]
    have m := mul_le_mul_of_nonneg_left lb (show 0 ≤ (N:ℝ)^3 by positivity)
    have k := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*(N:ℝ)+51 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right a (show (0:ℝ)≤N by positivity)]
  have u : 2*N+51 < (Nat.primesLE (N^3)).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast big
  have t : (Nat.primesLE N).card ≤ N+1 := by
    rw [← Finset.card_range (N+1)]
    exact Finset.card_le_card fun _ hi => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hi).1)
  have v := Finset.le_card_sdiff (Nat.primesLE N) (Nat.primesLE (N^3))
  omega
#print axioms many_primes
