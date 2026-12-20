import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1
import Mathlib

-- Credit: @vavo
open Filter RiemannZetaMoments

private lemma moment_pos (k : ℕ) {T : ℝ} (hT : 0 < T) : 0 < moment k T := by
  let z : ℝ → ℂ := fun t => 1 / 2 + Complex.I * t
  have hc : Continuous z := by unfold z; fun_prop
  have hi (t : ℝ) : (z t).im = t := by simp [z]
  have hz : Continuous (fun t => riemannZeta (z t)) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (s := z t) ?_).continuousAt.comp hc.continuousAt
    intro he
    have := congrArg Complex.re he
    norm_num [z] at this
  have hw : ∃ t ∈ Set.Icc 0 T, riemannZeta (z t) ≠ 0 := by
    by_contra! h
    have hf := ((isCompact_Icc (a := 0) (b := T)).image hc).inter_riemannZetaZeros_finite
    apply Set.Icc_infinite hT
    apply (hf.image Complex.im).subset
    exact fun t ht => ⟨z t, ⟨⟨t, ht, rfl⟩, mem_riemannZetaZeros.mpr (h t ht)⟩, hi t⟩
  obtain ⟨t, ht, hn⟩ := hw
  unfold moment
  refine mul_pos (one_div_pos.mpr hT) (intervalIntegral.integral_pos hT
    (hz.norm.pow (2 * k)).continuousOn (fun x _ => by positivity) ?_)
  exact ⟨t, ht, pow_pos (norm_pos_iff.mpr hn) _⟩

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1.H2 := by
  intro h
  have transfer (k : ℕ) : ∃ c > (0 : ℝ), Asymptotics.IsEquivalent atTop
      (moment k) (fun T => c * Real.log T ^ (k ^ 2)) := by
    have hp := (h k).symm.eventually_pos
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht => moment_pos k ht)
    obtain ⟨T, ht, hb⟩ := (hp.and (eventually_gt_atTop (1 : ℝ))).exists
    exact ⟨_, pos_of_mul_pos_left ht (pow_nonneg (Real.log_pos hb).le _), h k⟩
  exact ⟨transfer 1, transfer 2⟩
