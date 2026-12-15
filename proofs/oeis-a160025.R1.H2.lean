import OMAReductions.R_oeis_a160025_R1

-- Credit: @vavo
open Polynomial

theorem OMA.solution : OMA.R_oeis_a160025_R1.H2 := by
  have hd := degree_X_pow_add_C (n := 4) (by decide) (28642 : ℤ)
  have hm := monic_X_pow_add_C (28642 : ℤ) (n := 4) (by decide)
  refine ⟨⟨by rw [hd]; norm_num, ?_, by rw [hm.leadingCoeff]; norm_num⟩, ?_⟩
  · apply irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr (by norm_num))
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hd, Nat.cast_lt] at hn
      interval_cases n <;> norm_num [Ideal.mem_span_singleton, coeff_X_pow, coeff_C]
    · rw [hd]; norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [coeff_X_pow]
    · exact hm.isPrimitive
  · intro p hp
    have h1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
    by_cases h : (p : ℤ) ∣ 28643
    · refine ⟨2, ?_, ?_⟩ <;> norm_num <;> intro e <;> apply h1
      · simpa using dvd_sub h (dvd_mul_of_dvd_left e 14321)
      · simpa using dvd_sub (dvd_mul_of_dvd_left h 3821) (dvd_mul_of_dvd_left e 3819)
    · exact ⟨1, by simpa using h1, by simpa using h⟩
