import OMAStatements.S_mo_307775

open Real Set OMA.S_mo_307775

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / π) 0)
  let a : ℝ := (n : ℝ) * (2 * π)
  have hn₀ : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : M < a / 2 := by
    have h := (div_lt_iff₀ pi_pos).1 ((le_max_left (M / π) 0).trans_lt hn)
    dsimp [a]
    linarith
  let x (t : ℝ) := (1 + cos (a * t)) / 2
  let y (t : ℝ) := (1 + sin (a * t)) / 2
  have hl (t : ℝ) : HasDerivAt (fun u => a * u) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hx (t : ℝ) : HasDerivAt x (-sin (a * t) * a / 2) t := by
    simpa [x, Function.comp_def] using
      ((((hasDerivAt_cos (a * t)).comp t (hl t)).const_add (1 : ℝ)).div_const 2)
  have hy (t : ℝ) : HasDerivAt y (cos (a * t) * a / 2) t := by
    simpa [y, Function.comp_def] using
      ((((hasDerivAt_sin (a * t)).comp t (hl t)).const_add (1 : ℝ)).div_const 2)
  have dx : deriv x = fun t => -sin (a * t) * a / 2 := funext fun t => (hx t).deriv
  have dy : deriv y = fun t => cos (a * t) * a / 2 := funext fun t => (hy t).deriv
  have ddx (t : ℝ) : deriv (deriv x) t = -(cos (a * t) * a) * a / 2 := by
    rw [dx]
    simpa [Function.comp_def] using
      (((((hasDerivAt_sin (a * t)).comp t (hl t)).neg).mul_const a).div_const 2).deriv
  have ddy (t : ℝ) : deriv (deriv y) t = (-sin (a * t) * a) * a / 2 := by
    rw [dy]
    simpa [Function.comp_def] using
      ((((hasDerivAt_cos (a * t)).comp t (hl t)).mul_const a).div_const 2).deriv
  have hspeed (t : ℝ) : speed x y t = a / 2 := by
    rw [speed, dx, dy]
    have h : (-sin (a * t) * a / 2) ^ 2 + (cos (a * t) * a / 2) ^ 2 =
        (a / 2) ^ 2 := by
      linear_combination (a / 2) ^ 2 * sin_sq_add_cos_sq (a * t)
    rw [h, sqrt_sq (by positivity)]
  have hshift (t : ℝ) : a * (t + 1) = a * t + (n : ℝ) * (2 * π) := by
    dsimp [a]
    ring
  refine ⟨x, y, fun k => by dsimp [x]; fun_prop, fun k => by dsimp [y]; fun_prop, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [x, hshift, cos_add_nat_mul_two_pi]
  · intro t
    simp [y, hshift, sin_add_nat_mul_two_pi]
  · intro t _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [hspeed]; exact hM⟩
    · dsimp [x]; linarith [neg_one_le_cos (a * t)]
    · dsimp [x]; linarith [cos_le_one (a * t)]
    · dsimp [y]; linarith [neg_one_le_sin (a * t)]
    · dsimp [y]; linarith [sin_le_one (a * t)]
  · intro t
    rw [curvature, hspeed, ddx, ddy, dx, dy]
    have h : -sin (a * t) * a / 2 * (-sin (a * t) * a * a / 2) -
        cos (a * t) * a / 2 * (-(cos (a * t) * a) * a / 2) = a ^ 3 / 4 := by
      linear_combination (a ^ 3 / 4) * sin_sq_add_cos_sq (a * t)
    rw [h, abs_of_pos (by positivity : 0 < a ^ 3 / 4)]
    field_simp [ha.ne']
    <;> ring
