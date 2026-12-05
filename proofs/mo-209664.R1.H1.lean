import OMAReductions.R_mo_209664_R1
import Mathlib

open OMA.R_mo_209664_R1

/-- The two conjugates √3 + √2 and √3 − √2 are reciprocals with sum 2√3. -/
private theorem irrational_conjugate (sumMode : Bool) :
    Irrational (if sumMode then Real.sqrt 3 + Real.sqrt 2
      else Real.sqrt 3 - Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hprod : (q : ℝ) * (2 * Real.sqrt 3 - q) = 1 := by
    rw [hq]
    cases sumMode <;> simp <;> linear_combination h3 - h2
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using (by decide : Nat.Prime 3).irrational_sqrt
  apply hirr.ne_rat ((q + q⁻¹) / 2)
  push_cast
  linarith only [inv_eq_of_mul_eq_one_right hprod]

theorem OMA.solution : OMA.R_mo_209664_R1.H1 := by
  intro n z hz
  obtain ⟨C, hC0, hC, hstep⟩ := agreement_tails
  obtain ⟨k, hk⟩ := agreement_prefix hstep n
  rw [hC0, hz] at hk
  have hCn : C n = ((z - k : ℤ) : ℝ) := by
    push_cast
    linarith only [hk]
  have hb := hC n
  rw [hCn] at hb
  norm_cast at hb
  obtain ⟨mode, hmode⟩ : ∃ mode : Bool, (if mode then C n else 1 - C n) = 0 := by
    have hend : z - k = 0 ∨ z - k = 1 := by omega
    rcases hend with h0 | h1
    · exact ⟨true, by simp [hCn, h0]⟩
    · exact ⟨false, by simp [hCn, h1]⟩
  obtain ⟨D, T, u, hform, hT, hD, dstep, tstep, hshift⟩ := signed_tails C hC hstep mode
  have hDn : D n = 0 := by
    simpa [hform n, hmode] using tail_domination hT hD dstep tstep n
  obtain ⟨m, hm⟩ := hshift n
  exact ((irrational_conjugate mode).ratCast_mul (q := (2 : ℚ) ^ n) (by positivity)).ne_int m
    (by simpa [hDn] using hm)
