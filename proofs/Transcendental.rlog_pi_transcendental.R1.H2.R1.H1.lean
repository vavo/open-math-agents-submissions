import OMAReductions.R_Transcendental_rlog_pi_transcendental_R1_H2_R1

-- Step Transcendental.rlog_pi_transcendental.R1.H2.R1.H1: hypothesis H1 of reduction Transcendental.rlog_pi_transcendental.R1.H2.R1
-- Credit: @vavo

open Real Real.Wallis Finset

private lemma product_eq (m : ℕ) :
    (∏ k ∈ Icc 1 m, (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1)) = W m := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih, W_succ]
    congr 1
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring

private lemma estimate (m : ℕ) :
    (m : ℝ) * |log π - log (2 * W m)| ≤ 1 := by
  have lower := le_W m
  have upper := W_le m
  have pos : 0 < W m := lt_of_lt_of_le (by positivity) lower
  have den : 0 < 2 * W m := by positivity
  have le : 2 * W m ≤ π := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log den le)), ← log_div pi_ne_zero den.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pi_pos den))
    (Nat.cast_nonneg m)).trans
  rw [mul_sub, mul_one, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ den]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 2)] at lower
  nlinarith [pi_pos]

theorem OMA.solution : OMA.R_Transcendental_rlog_pi_transcendental_R1_H2_R1.H1 := by
  intro n _
  change (n : ℝ) * n * |log π - log (2 * ∏ k ∈ Icc 1 (n ^ 2),
    (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1))| ≤ 1
  rw [product_eq]
  rw [← sq (n : ℝ), ← Nat.cast_pow]
  exact estimate (n ^ 2)
