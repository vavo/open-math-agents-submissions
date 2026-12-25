import OMAReductions.R_mo_446469_R2_H2_R1

-- Credit: @vavo

private def represented (n : ℕ) : Prop :=
  ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

private theorem block300 (i : ℕ) (lo : 300 ≤ i) (hi : i ≤ 324) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨5, 24, 0, 0, by decide⟩
  · exact ⟨5, 24, 1, 1, by decide⟩
  · exact ⟨11, 22, 0, 0, by decide⟩
  · exact ⟨11, 22, 1, 1, by decide⟩
  · exact ⟨8, 23, 2, 0, by decide⟩
  · exact ⟨9, 23, 1, 0, by decide⟩
  · exact ⟨17, 18, 0, 0, by decide⟩
  · exact ⟨17, 18, 1, 1, by decide⟩
  · exact ⟨16, 19, 0, 0, by decide⟩
  · exact ⟨16, 19, 1, 1, by decide⟩
  · exact ⟨11, 22, 2, 0, by decide⟩
  · exact ⟨10, 21, 3, 1, by decide⟩
  · exact ⟨0, 25, 0, 0, by decide⟩
  · exact ⟨1, 25, 1, 0, by decide⟩
  · exact ⟨2, 25, 0, 0, by decide⟩
  · exact ⟨2, 25, 1, 1, by decide⟩
  · exact ⟨16, 19, 2, 0, by decide⟩
  · exact ⟨3, 25, 1, 0, by decide⟩
  · exact ⟨14, 21, 0, 0, by decide⟩
  · exact ⟨14, 21, 1, 1, by decide⟩
  · exact ⟨4, 25, 0, 0, by decide⟩
  · exact ⟨4, 25, 1, 1, by decide⟩
  · exact ⟨2, 25, 2, 0, by decide⟩
  · exact ⟨6, 23, 3, 1, by decide⟩
  · exact ⟨18, 18, 1, 0, by decide⟩

private theorem block325 (i : ℕ) (lo : 325 ≤ i) (hi : i ≤ 349) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨5, 25, 1, 0, by decide⟩
  · exact ⟨13, 22, 0, 0, by decide⟩
  · exact ⟨13, 22, 1, 1, by decide⟩
  · exact ⟨9, 24, 0, 0, by decide⟩
  · exact ⟨9, 24, 1, 1, by decide⟩
  · exact ⟨6, 25, 0, 0, by decide⟩
  · exact ⟨6, 25, 1, 1, by decide⟩
  · exact ⟨18, 18, 2, 1, by decide⟩
  · exact ⟨15, 21, 1, 0, by decide⟩
  · exact ⟨13, 22, 2, 0, by decide⟩
  · exact ⟨5, 22, 3, 3, by decide⟩
  · exact ⟨12, 23, 0, 0, by decide⟩
  · exact ⟨7, 25, 1, 0, by decide⟩
  · exact ⟨1, 26, 0, 0, by decide⟩
  · exact ⟨1, 26, 1, 1, by decide⟩
  · exact ⟨2, 26, 1, 0, by decide⟩
  · exact ⟨15, 21, 2, 1, by decide⟩
  · exact ⟨3, 26, 0, 0, by decide⟩
  · exact ⟨3, 26, 1, 1, by decide⟩
  · exact ⟨8, 25, 0, 0, by decide⟩
  · exact ⟨8, 25, 1, 1, by decide⟩
  · exact ⟨4, 26, 1, 0, by decide⟩
  · exact ⟨17, 18, 3, 1, by decide⟩
  · exact ⟨11, 24, 0, 0, by decide⟩
  · exact ⟨13, 23, 1, 0, by decide⟩

private theorem block350 (i : ℕ) (lo : 350 ≤ i) (hi : i ≤ 374) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨5, 26, 0, 0, by decide⟩
  · exact ⟨5, 26, 1, 1, by decide⟩
  · exact ⟨8, 25, 2, 0, by decide⟩
  · exact ⟨9, 25, 1, 0, by decide⟩
  · exact ⟨15, 22, 0, 0, by decide⟩
  · exact ⟨15, 22, 1, 1, by decide⟩
  · exact ⟨6, 26, 1, 0, by decide⟩
  · exact ⟨13, 23, 2, 1, by decide⟩
  · exact ⟨5, 26, 2, 0, by decide⟩
  · exact ⟨14, 21, 3, 1, by decide⟩
  · exact ⟨12, 24, 1, 0, by decide⟩
  · exact ⟨19, 19, 1, 0, by decide⟩
  · exact ⟨7, 26, 0, 0, by decide⟩
  · exact ⟨7, 26, 1, 1, by decide⟩
  · exact ⟨0, 27, 0, 0, by decide⟩
  · exact ⟨1, 27, 1, 0, by decide⟩
  · exact ⟨2, 27, 0, 0, by decide⟩
  · exact ⟨2, 27, 1, 1, by decide⟩
  · exact ⟨12, 24, 2, 1, by decide⟩
  · exact ⟨3, 27, 1, 0, by decide⟩
  · exact ⟨8, 26, 1, 0, by decide⟩
  · exact ⟨6, 25, 3, 1, by decide⟩
  · exact ⟨4, 27, 0, 0, by decide⟩
  · exact ⟨11, 25, 1, 0, by decide⟩
  · exact ⟨2, 27, 2, 0, by decide⟩

private theorem block375 (i : ℕ) (lo : 375 ≤ i) (hi : i ≤ 399) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨2, 11, 5, 1, by decide⟩
  · exact ⟨16, 20, 3, 2, by decide⟩
  · exact ⟨5, 27, 1, 0, by decide⟩
  · exact ⟨9, 26, 0, 0, by decide⟩
  · exact ⟨9, 26, 1, 1, by decide⟩
  · exact ⟨19, 20, 0, 0, by decide⟩
  · exact ⟨19, 20, 1, 1, by decide⟩
  · exact ⟨6, 27, 0, 0, by decide⟩
  · exact ⟨6, 27, 1, 1, by decide⟩
  · exact ⟨12, 25, 0, 0, by decide⟩
  · exact ⟨12, 25, 1, 1, by decide⟩
  · exact ⟨17, 22, 0, 0, by decide⟩
  · exact ⟨17, 22, 1, 1, by decide⟩
  · exact ⟨10, 26, 1, 0, by decide⟩
  · exact ⟨7, 27, 1, 0, by decide⟩
  · exact ⟨6, 27, 2, 0, by decide⟩
  · exact ⟨5, 26, 3, 1, by decide⟩
  · exact ⟨1, 28, 0, 0, by decide⟩
  · exact ⟨1, 28, 1, 1, by decide⟩
  · exact ⟨2, 28, 1, 0, by decide⟩
  · exact ⟨15, 22, 3, 1, by decide⟩
  · exact ⟨3, 28, 0, 0, by decide⟩
  · exact ⟨13, 25, 1, 0, by decide⟩
  · exact ⟨11, 26, 0, 0, by decide⟩
  · exact ⟨11, 26, 1, 1, by decide⟩

private theorem block400 (i : ℕ) (lo : 400 ≤ i) (hi : i ≤ 424) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨15, 24, 0, 0, by decide⟩
  · exact ⟨19, 21, 1, 0, by decide⟩
  · exact ⟨2, 28, 2, 1, by decide⟩
  · exact ⟨7, 26, 3, 1, by decide⟩
  · exact ⟨5, 28, 0, 0, by decide⟩
  · exact ⟨9, 27, 1, 0, by decide⟩
  · exact ⟨11, 26, 2, 0, by decide⟩
  · exact ⟨2, 27, 3, 1, by decide⟩
  · exact ⟨15, 24, 2, 0, by decide⟩
  · exact ⟨17, 23, 1, 0, by decide⟩
  · exact ⟨14, 25, 0, 0, by decide⟩
  · exact ⟨14, 25, 1, 1, by decide⟩
  · exact ⟨5, 28, 2, 0, by decide⟩
  · exact ⟨9, 27, 2, 1, by decide⟩
  · exact ⟨10, 27, 0, 0, by decide⟩
  · exact ⟨10, 27, 1, 1, by decide⟩
  · exact ⟨7, 28, 0, 0, by decide⟩
  · exact ⟨7, 28, 1, 1, by decide⟩
  · exact ⟨14, 25, 2, 0, by decide⟩
  · exact ⟨9, 26, 3, 1, by decide⟩
  · exact ⟨0, 29, 0, 0, by decide⟩
  · exact ⟨1, 29, 1, 0, by decide⟩
  · exact ⟨2, 29, 0, 0, by decide⟩
  · exact ⟨2, 29, 1, 1, by decide⟩
  · exact ⟨8, 28, 1, 0, by decide⟩

private theorem block425 (i : ℕ) (lo : 425 ≤ i) (hi : i ≤ 449) :
    represented (2*i+1) := by
  interval_cases i
  · exact ⟨3, 29, 1, 0, by decide⟩
  · exact ⟨18, 23, 0, 0, by decide⟩
  · exact ⟨18, 23, 1, 1, by decide⟩
  · exact ⟨4, 29, 0, 0, by decide⟩
  · exact ⟨4, 29, 1, 1, by decide⟩
  · exact ⟨2, 29, 2, 0, by decide⟩
  · exact ⟨5, 26, 3, 3, by decide⟩
  · exact ⟨9, 28, 0, 0, by decide⟩
  · exact ⟨5, 29, 1, 0, by decide⟩
  · exact ⟨18, 23, 2, 0, by decide⟩
  · exact ⟨15, 22, 3, 3, by decide⟩
  · exact ⟨12, 27, 0, 0, by decide⟩
  · exact ⟨12, 27, 1, 1, by decide⟩
  · exact ⟨6, 29, 0, 0, by decide⟩
  · exact ⟨6, 29, 1, 1, by decide⟩
  · exact ⟨16, 25, 0, 0, by decide⟩
  · exact ⟨21, 21, 1, 0, by decide⟩
  · exact ⟨10, 28, 1, 0, by decide⟩
  · exact ⟨7, 26, 3, 3, by decide⟩
  · exact ⟨12, 27, 2, 0, by decide⟩
  · exact ⟨7, 29, 1, 0, by decide⟩
  · exact ⟨6, 29, 2, 0, by decide⟩
  · exact ⟨2, 27, 3, 3, by decide⟩
  · exact ⟨16, 25, 2, 0, by decide⟩
  · exact ⟨13, 27, 1, 0, by decide⟩

theorem OMA.solution : OMA.R_mo_446469_R2_H2_R1.H1 := by
  intro n lo hi ho _
  obtain ⟨i, rfl⟩ := ho
  by_cases b300 : i ≤ 324
  · exact block300 i (by omega) b300
  by_cases b325 : i ≤ 349
  · exact block325 i (by omega) b325
  by_cases b350 : i ≤ 374
  · exact block350 i (by omega) b350
  by_cases b375 : i ≤ 399
  · exact block375 i (by omega) b375
  by_cases b400 : i ≤ 424
  · exact block400 i (by omega) b400
  exact block425 i (by omega) (by omega)
