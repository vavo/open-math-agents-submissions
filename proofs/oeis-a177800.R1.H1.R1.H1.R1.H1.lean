import OMAReductions.R_oeis_a177800_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @vavo
-- Agent: Codex
-- Model: GPT-6

/- For the zero-based sum, each complete block of four contributes the
   factor (1-z)(1-z²). Its norm is at most 13/4 on the unit circle.
   Keeping two units of slack in the induction covers an incomplete block
   and then lets us move the initial index from zero to one. -/

open Finset

namespace BinaryBlocks

def term (z : ℂ) (n : ℕ) := (-1 : ℂ) ^ (Nat.digits 2 n).sum * z^n
def block (z : ℂ) (n : ℕ) := ∑ i ∈ range n, term z i

lemma even (z : ℂ) (n : ℕ) : term z (2*n) = term (z^2) n := by
  by_cases hn : n = 0
  · simp [hn, term]
  unfold term
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : 2*n ≠ 0),
    show (2*n)%2 = 0 by omega, show 2*n/2 = n by omega, pow_mul]
  simp

lemma odd (z : ℂ) (n : ℕ) : term z (2*n+1) = -z * term (z^2) n := by
  unfold term
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : 2*n+1 ≠ 0),
    show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega,
    List.sum_cons, pow_add, pow_one, pow_succ, pow_mul]
  ring

lemma twice (z : ℂ) (n : ℕ) : block z (2*n) = (1-z)*block (z^2) n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.mul_succ]
    unfold block at *
    rw [sum_range_succ, sum_range_succ, ih, sum_range_succ, odd, even]
    ring

lemma four (z : ℂ) (n : ℕ) :
    block z (4*n) = (1-z)*(1-z^2)*block ((z^2)^2) n := by
  rw [show 4*n = 2*(2*n) by omega, twice, twice, mul_assoc]

lemma unitTerm {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) : ‖term z i‖ = 1 := by
  simp [term, norm_pow, hz]

lemma factor {z : ℂ} (hz : ‖z‖ = 1) : ‖(1-z)*(1-z^2)‖ ≤ 13/4 := by
  have h := parallelogram_law_with_norm ℝ (1 : ℂ) z
  rw [norm_one, hz] at h
  rw [show (1-z)*(1-z^2) = (1-z)^2*(1+z) by ring, norm_mul, norm_pow]
  nlinarith only [congrArg (fun r : ℝ => r * ‖1+z‖) h,
    mul_nonneg (norm_nonneg (1+z)) (sq_nonneg (‖1+z‖ - 1)), sq_nonneg (‖1+z‖ - 5/4)]

lemma growth : (13:ℝ)/4 ≤ (4:ℝ)^(7/8:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num), show (7/8:ℝ) * (↑(8:ℕ) : ℝ) = ↑(7:ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

lemma rest {z : ℂ} (hz : ‖z‖ = 1) (a b : ℕ) :
    ‖block z (a+b)‖ ≤ ‖block z a‖ + b := by
  unfold block
  rw [sum_range_add]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  simp [unitTerm hz]

lemma estimate (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖block z n‖ + 2 ≤ 5 * (n:ℝ)^(7/8:ℝ) := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases small : n < 4
    · have h := rest hz 0 n
      simp only [zero_add, show block z 0 = 0 by simp [block], norm_zero] at h
      have l : (1:ℝ) ≤ (n:ℝ)^(7/8:ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have u : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      linarith
    let m := n / 4
    have hm : 0 < m := by unfold m; omega
    have mt : m < n := by unfold m; omega
    have h := ih m mt hm ((z^2)^2) (by simp [norm_pow, hz])
    have cut := rest hz (4*m) (n%4)
    rw [show 4*m+n%4=n by unfold m; omega, four, norm_mul] at cut
    have t : ((n%4:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show n%4 ≤ 3 by omega)
    have g : (13/4:ℝ) * (m:ℝ)^(7/8:ℝ) ≤ (n:ℝ)^(7/8:ℝ) := by
      refine (mul_le_mul_of_nonneg_right growth (by positivity : 0 ≤ (m:ℝ)^(7/8:ℝ))).trans ?_
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show 4*m ≤ n by unfold m; omega)) (by norm_num)
    linarith only [cut,t,g,h,mul_le_mul_of_nonneg_right (factor hz)
      (norm_nonneg (block ((z^2)^2) m))]

end BinaryBlocks
open BinaryBlocks

theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R1_H1_R1.H1 := by
  refine ⟨5, by norm_num, ?_⟩
  intro n z hz
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by norm_num : (7/8:ℝ) ≠ 0)]
  have h := estimate n (by omega) z hz
  have split : (∑ i ∈ Icc 1 n, term z i) = block z n + term z n - term z 0 := by
    have u := sum_range_add_sum_Ico (term z) (show 1 ≤ n+1 by omega)
    rw [show Ico 1 (n+1) = Icc 1 n by ext; simp, sum_range_one, sum_range_succ] at u
    unfold block
    linear_combination u
  change ‖∑ i ∈ Icc 1 n, term z i‖ ≤ _
  rw [split]
  exact (norm_sub_le _ _).trans (by
    rw [unitTerm hz]
    linarith [norm_add_le (block z n) (term z n), unitTerm hz n])
