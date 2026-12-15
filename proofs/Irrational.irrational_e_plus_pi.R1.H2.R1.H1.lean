import OMAReductions.R_Irrational_irrational_e_plus_pi_R1_H2_R1

-- Step Irrational.irrational_e_plus_pi.R1.H2.R1.H1: hypothesis H1 of reduction Irrational.irrational_e_plus_pi.R1.H2.R1
-- Credit: @vavo

open Finset

-- Two terms beyond the integral part suffice to bound the scaled tail.
theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1.H1 := by
  refine ⟨2, fun n hn => ?_⟩
  let S := ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (n.factorial : ℝ) * S = z := by
    refine ⟨∑ i ∈ range (n+1), ((n.factorial / i.factorial : ℕ) : ℤ), ?_⟩
    unfold S
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial (by simpa using hi)) (by positivity)]
    ring
  have h := Real.exp_bound (x := 1) (by norm_num) (n := n+3) (by omega)
  simp only [abs_one, one_pow, one_mul, sum_range_succ (n := n+2), sum_range_succ (n := n+1),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n.factorial : ℝ) := by positivity
  let y := (n.factorial : ℝ) * Real.exp 1 - z
  have est : |((n:ℝ)+1)*y - 1 - 1/(n+2:ℝ)| ≤ ((n:ℝ)+4) / (((n:ℝ)+3)^2 * (n+2:ℝ)) := by
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*n.factorial by positivity)
    rw [← abs_of_nonneg (show 0 ≤ ((n:ℝ)+1)*n.factorial by positivity), ← abs_mul, abs_of_nonneg (show 0 ≤ ((n:ℝ)+1)*n.factorial by positivity)] at h'
    unfold y
    rw [← hz]
    unfold S
    convert! h' using 1
    · congr 1
      field_simp
      ring
    · field_simp
      ring
  have small : ((n:ℝ)+4) / (((n:ℝ)+3)^2 * (n+2:ℝ)) < 1/(n+2:ℝ) := by
    field_simp
    nlinarith
  have hdiv : 1/(n+2:ℝ) ≤ 1/2 := by field_simp; linarith
  obtain ⟨l,u⟩ := abs_lt.mp (est.trans_lt small)
  have lo : 1 < ((n:ℝ)+1)*y := by linarith
  have hi : ((n:ℝ)+1)*y < 2 := by linarith
  have h0 : 0 < y := pos_of_mul_pos_right (by linarith : 0 < ((n:ℝ)+1)*y) (by positivity)
  have h1 : y < 1 := by nlinarith
  have fl : ⌊(n.factorial : ℝ) * Real.exp 1⌋ = z :=
    Int.floor_eq_iff.mpr ⟨by unfold y at h0; linarith, by unfold y at h1; linarith⟩
  dsimp only [Int.fract]
  rw [fl]
  exact ⟨lo,hi⟩
