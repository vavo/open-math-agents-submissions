import OMAReductions.R_oeis_a308950_R1_H2_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a308950_R1_H2_R1_H2_R1.H1 := by
  intro r hr n hlo hhi
  rcases hr with rfl | rfl
  · interval_cases n
    · exact ⟨691, 10, 2, by norm_num⟩
    · exact ⟨3769, 11, 1, by norm_num⟩
    · exact ⟨9151, 8, 1, by norm_num⟩
    · exact ⟨709, 10, 2, by norm_num⟩
    · exact ⟨5323, 9, 2, by norm_num⟩
    · exact ⟨3793, 11, 1, by norm_num⟩
    · exact ⟨727, 10, 2, by norm_num⟩
    · exact ⟨733, 10, 2, by norm_num⟩
    · exact ⟨739, 10, 2, by norm_num⟩
    · exact ⟨3049, 8, 3, by norm_num⟩
    · exact ⟨3823, 11, 1, by norm_num⟩
    · exact ⟨757, 10, 2, by norm_num⟩
    · exact ⟨6907, 10, 1, by norm_num⟩
    · exact ⟨769, 10, 2, by norm_num⟩
    · exact ⟨3847, 11, 1, by norm_num⟩
    · exact ⟨3853, 11, 1, by norm_num⟩
    · exact ⟨787, 10, 2, by norm_num⟩
    · exact ⟨9241, 8, 1, by norm_num⟩
    · exact ⟨5407, 9, 2, by norm_num⟩
    · exact ⟨3877, 11, 1, by norm_num⟩
  · interval_cases n
    · exact ⟨3761, 11, 1, by norm_num⟩
    · exact ⟨3767, 11, 1, by norm_num⟩
    · exact ⟨701, 10, 2, by norm_num⟩
    · exact ⟨3779, 11, 1, by norm_num⟩
    · exact ⟨6857, 10, 1, by norm_num⟩
    · exact ⟨719, 10, 2, by norm_num⟩
    · exact ⟨3797, 11, 1, by norm_num⟩
    · exact ⟨3803, 11, 1, by norm_num⟩
    · exact ⟨3041, 8, 3, by norm_num⟩
    · exact ⟨743, 10, 2, by norm_num⟩
    · exact ⟨3821, 11, 1, by norm_num⟩
    · exact ⟨6899, 10, 1, by norm_num⟩
    · exact ⟨3833, 11, 1, by norm_num⟩
    · exact ⟨6911, 10, 1, by norm_num⟩
    · exact ⟨773, 10, 2, by norm_num⟩
    · exact ⟨3851, 11, 1, by norm_num⟩
    · exact ⟨5393, 9, 2, by norm_num⟩
    · exact ⟨3863, 11, 1, by norm_num⟩
    · exact ⟨797, 10, 2, by norm_num⟩
    · exact ⟨6947, 10, 1, by norm_num⟩
