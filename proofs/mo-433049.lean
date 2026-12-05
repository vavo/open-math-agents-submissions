import OMAStatements.S_mo_433049
import Mathlib

open Filter MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_433049.main := by
  intro a b hab h
  obtain ⟨T, C, -, -, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt T
  have hbig := (tendsto_rpow_atTop (sub_pos.mpr hn)).eventually_gt_atTop (C (n+1) * 2^n)
  obtain ⟨P, ⟨w, hw, hsup, hb, hnorm⟩, hbig, hP⟩ :=
    (h.and (hbig.and (eventually_gt_atTop (0 : ℝ)))).exists
  let B := b + 2/P
  have hwidth : 0 < 2/P := by positivity
  have hB : b < B := lt_add_of_pos_right _ hwidth
  have hzero : w =ᶠ[nhds B] (fun _ ↦ 0) := by
    have hcut : b + 1/P < B := by
      dsimp [B]
      linarith [div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hP]
    filter_upwards [Ioi_mem_nhds hcut] with x hx
    by_contra hx'
    exact (not_le_of_gt hx) (hsup hx').2
  have hz (m) : iteratedDeriv m w B = 0 := by
    rw [hzero.iteratedDeriv_eq m]
    exact iteratedDeriv_const_zero
  have hd (m) := ContDiff.differentiable_iteratedDeriv m hw (by simp)
  have grow (m : ℕ) : ∃ c ∈ Ico b B, (P/2)^m ≤ |iteratedDeriv m w c| := by
    induction m with
    | zero =>
      refine ⟨b, ⟨le_rfl, hB⟩, ?_⟩
      simpa using (hb b ⟨hab, le_rfl⟩).trans (le_abs_self (w b))
    | succ m ih =>
      obtain ⟨c, hc, hc'⟩ := ih
      obtain ⟨d, hcd, he⟩ := exists_deriv_eq_slope (iteratedDeriv m w) hc.2
        (hd m).continuous.continuousOn (hd m).differentiableOn
      refine ⟨d, ⟨hc.1.trans hcd.1.le, hcd.2⟩, ?_⟩
      rw [iteratedDeriv_succ, he, hz, zero_sub, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hc.2)]
      calc
        (P/2)^(m+1) = (P/2)^m / (2/P) := by rw [pow_succ]; field_simp
        _ ≤ _ := div_le_div₀ (abs_nonneg _) hc' (sub_pos.mpr hc.2) (by dsimp [B]; linarith [hc.1])
  obtain ⟨c, hc, hl⟩ := grow n
  obtain ⟨hi, hu⟩ := hnorm (n+1)
  have hint : (∫ x in c..B, iteratedDeriv (n+1) w x) = -iteratedDeriv n w c := by
    rw [iteratedDeriv_succ, intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hd n x)]
    · rw [hz, zero_sub]
    · rw [← iteratedDeriv_succ]
      exact (hd (n+1)).continuous.intervalIntegrable c B
  have hlow : (P/2)^n ≤ ∫ x : ℝ, |iteratedDeriv (n+1) w x| := by
    calc
      _ ≤ ‖∫ x in c..B, iteratedDeriv (n+1) w x‖ := by
        simpa [hint, Real.norm_eq_abs] using hl
      _ ≤ ∫ x in c..B, |iteratedDeriv (n+1) w x| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm
            (f := iteratedDeriv (n+1) w) (μ := volume) hc.2.le)
      _ ≤ _ := by
        rw [intervalIntegral.integral_of_le hc.2.le]
        exact setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hpow := hlow.trans hu
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)] at hpow
  have hpower : P^T * P^((n:ℝ)-T) = P^n := by
    rw [← Real.rpow_add hP, show T + ((n:ℝ)-T) = n by ring, Real.rpow_natCast]
  have hlt := (mul_lt_mul_of_pos_left hbig (Real.rpow_pos_of_pos hP T)).trans_eq hpower
  exact hlt.not_ge (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hpow)
