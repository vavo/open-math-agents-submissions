import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a309121_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨62477, by norm_num⟩
  · exact ⟨62827, by norm_num⟩
  · exact ⟨63179, by norm_num⟩
  · exact ⟨63541, by norm_num⟩
  · exact ⟨63863, by norm_num⟩
  · exact ⟨64237, by norm_num⟩
  · exact ⟨64613, by norm_num⟩
  · exact ⟨64969, by norm_num⟩
  · exact ⟨65327, by norm_num⟩
  · exact ⟨65699, by norm_num⟩
  · exact ⟨66047, by norm_num⟩
  · exact ⟨66413, by norm_num⟩
  · exact ⟨66791, by norm_num⟩
  · exact ⟨67157, by norm_num⟩
  · exact ⟨67523, by norm_num⟩
  · exact ⟨67891, by norm_num⟩
  · exact ⟨68261, by norm_num⟩
  · exact ⟨68611, by norm_num⟩
  · exact ⟨69001, by norm_num⟩
  · exact ⟨69371, by norm_num⟩
