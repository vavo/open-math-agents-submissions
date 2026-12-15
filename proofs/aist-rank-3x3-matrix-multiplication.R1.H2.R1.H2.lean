import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1

-- Step aist-rank-3x3-matrix-multiplication.R1.H2.R1.H2: hypothesis H2 of reduction aist-rank-3x3-matrix-multiplication.R1.H2.R1
-- Credit: @vavo

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1.H2 := by
  intro u v w h a b c d e f
  have pick (x : Fin 3 → Fin 3 → ℚ) (s t : Fin 3) :
      (∑ i, ∑ j, x i j * Matrix.single s t (1 : ℚ) i j) = x s t := by
    simp [Matrix.single, ite_and]
  specialize h (Matrix.single a b 1) (Matrix.single c d 1) (Matrix.single e f 1)
  simp only [pick] at h
  rw [← h, Matrix.mul_assoc, Matrix.trace_single_mul]
  by_cases hbc : b = c
  · subst c
    rw [Matrix.single_mul_apply_same]
    simp [Matrix.single, eq_comm]
  · simp [Matrix.mul_apply, Matrix.single, Ne.symm hbc, hbc]
