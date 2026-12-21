import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1

-- Adapted from @DiscoCharlie’s proof of the parent step in #192780.
theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1.H1 := by
  intro G hray f hf hcl
  exact hray ⟨f, hf, fun n => hcl n (n + 1) (by omega)⟩
