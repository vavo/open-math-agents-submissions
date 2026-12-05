import OMAStatements.S_mo_260077

namespace OMA.P260077
open Real intervalIntegral

private theorem moment (k : ℕ) :
    (∫ t in (0 : ℝ)..1, |sin (2 * π * t)| ^ k) = π⁻¹ * ∫ x in 0..π, sin x ^ k := by
  let f (x : ℝ) := |sin x| ^ k
  have hf : Continuous f := (continuous_sin.abs.pow k)
  have hshift : (∫ x in π..(2 * π), f x) = ∫ x in 0..π, f x := by
    calc
      _ = ∫ x in 0 + π..π + π, f x := by simp [two_mul]
      _ = ∫ x in 0..π, f (x + π) := (integral_comp_add_right f π).symm
      _ = _ := by simp [f, sin_add_pi]
  have hpos : (∫ x in 0..π, f x) = ∫ x in 0..π, sin x ^ k := by
    apply integral_congr
    rw [Set.uIcc_of_le pi_pos.le]
    intro x hx
    simp [f, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  change (∫ t in (0 : ℝ)..1, f (2 * π * t)) = _
  rw [integral_comp_mul_left f (by positivity), mul_zero, mul_one, smul_eq_mul,
    ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π)),
    hshift, hpos]
  field_simp [pi_ne_zero] <;> ring

end OMA.P260077

open Real intervalIntegral OMA.P260077 in
theorem OMA.solution : type_of% @OMA.S_mo_260077.main := by
  refine ⟨-1 / 3, 0, ?_⟩
  have key (t : ℝ) :
      |sin (2 * π * t) + -1 / 3 * sin (6 * π * t) + 0 * sin (10 * π * t)| =
        (4 / 3) * |sin (2 * π * t)| ^ 3 := by
    rw [show 6 * π * t = 3 * (2 * π * t) by ring, sin_three_mul]
    rw [show sin (2 * π * t) + -1 / 3 *
      (3 * sin (2 * π * t) - 4 * sin (2 * π * t) ^ 3) + 0 * sin (10 * π * t) =
      (4 / 3) * sin (2 * π * t) ^ 3 by ring, abs_mul, abs_pow, abs_of_nonneg (by norm_num)]
  simp_rw [key]
  rw [integral_const_mul, moment, show (∫ t in (0 : ℝ)..1, |sin (2 * π * t)|) =
    (∫ t in (0 : ℝ)..1, |sin (2 * π * t)| ^ 1) by simp, moment]
  norm_num [integral_sin]
  linarith [inv_pos.mpr pi_pos]
