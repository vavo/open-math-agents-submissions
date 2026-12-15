import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Step Schinzel.schinzel_conjecture.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Schinzel.schinzel_conjecture.R1.H2.R1.H1.R1.H2.R1
-- Credit: @vavo

import Mathlib.Analysis.Polynomial.Basic

open Filter Polynomial

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro g hd hl
  have hi : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have ht := (g.map (Int.castRingHom ℝ)).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [← natDegree_pos_iff_degree_pos, natDegree_map_eq_of_injective hi]; exact hd)
    (by rw [leadingCoeff_map_of_injective hi]; change (0 : ℝ) ≤ ↑g.leadingCoeff; exact_mod_cast hl.le)
  filter_upwards [(ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop 0)] with a ha
  have he : (g.map (Int.castRingHom ℝ)).eval (a : ℝ) = (↑(g.eval (a : ℤ)) : ℝ) := by
    rw [eval_map]
    simp
  change 0 < (g.map (Int.castRingHom ℝ)).eval (a : ℝ) at ha
  rw [he] at ha
  exact_mod_cast ha
