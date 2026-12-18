import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

-- Credit: @vavo
-- As in the parent proof (proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H2.lean),
-- the sparse case is impossible. Here the fifth power dominates the square.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H4 := by
  refine ⟨5, 1, 1, le_rfl, le_rfl, zero_lt_one, ?_⟩
  intro N S hN _ _ hs hsmall _ _ hbound
  exfalso
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs' : 0 < (S.card : ℝ) := by exact_mod_cast hs
  have hsq : (S.card : ℝ) ^ 2 < N := by exact_mod_cast hsmall
  have hle : S.card ≤ N := by nlinarith
  have hbase : 1 ≤ 4 * (N : ℝ) / S.card := by
    rw [le_div_iff₀ hs']
    linarith [show (S.card : ℝ) ≤ N by exact_mod_cast hle]
  rw [Real.rpow_one, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by positivity)] at hbound
  have h := (pow_le_pow_right₀ hbase (by decide : 2 ≤ 5)).trans hbound
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  nlinarith [mul_lt_mul_of_pos_left hsq hn]
