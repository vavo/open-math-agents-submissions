import OMAReductions.R_mo_496608_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H3 := by
  intro n m K inst x h
  have pair := h 1 0 (by simp)
  have nz (a : Fin n) : x 1 a - x 0 a ≠ 0 := by
    intro e
    have z : (∏ i, (x 1 i - x 0 i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) e
    rw [z] at pair
    simp at pair
  refine ⟨fun i a => (x i a - x 0 a) / (x 1 a - x 0 a), ?_, ?_, ?_⟩
  · funext a
    simp
  · funext a
    exact div_self (nz a)
  · intro i j ne
    simp only [← sub_div, sub_sub_sub_cancel_right, Finset.prod_div_distrib, div_pow,
      h i j ne, pair, div_one]
