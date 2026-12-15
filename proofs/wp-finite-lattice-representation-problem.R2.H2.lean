import OMAReductions.R_wp_finite_lattice_representation_problem_R2

-- Step wp-finite-lattice-representation-problem.R2.H2: hypothesis H2 of reduction wp-finite-lattice-representation-problem.R2
-- Credit: @vavo

theorem OMA.solution : OMA.R_wp_finite_lattice_representation_problem_R2.H2 := by
  intro G _ _ H
  exact ⟨G ⧸ H, inferInstance, inferInstance, ((1 : G) : G ⧸ H),
    fun x => MulAction.exists_smul_eq G _ x, MulAction.stabilizer_quotient H⟩
