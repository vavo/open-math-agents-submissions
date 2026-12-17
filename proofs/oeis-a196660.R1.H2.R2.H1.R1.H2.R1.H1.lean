import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi ho
  interval_cases n
  · exact absurd ho (by decide)
  · exact ⟨6917, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2309, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨13883, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨13907, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨4643, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨4651, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨9319, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2333, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨7013, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2341, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
