import OMAReductions.R_oeis_a073330_R1_H2_R1

-- Credit: @vavo

open Filter Topology Finset

private lemma sum_logs (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log k = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [h, sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

theorem OMA.solution : OMA.R_oeis_a073330_R1_H2_R1.H1 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 - (Real.log n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have h : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_pos h
    rw [sum_logs, le_div_iff₀ (by positivity)]
    have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    calc
      _ = (n : ℝ) * Real.log n - n := by field_simp
      _ ≤ _ := by linarith [Stirling.le_log_factorial_stirling (n := n) (by omega)]
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have h : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_pos h
    rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, Real.log n := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
        exact Real.log_le_log (by positivity) (by exact_mod_cast hkn)
      _ = _ := by simp
