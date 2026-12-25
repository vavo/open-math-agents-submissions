import OMAReductions.R_oeis_a282933_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a282933_R1_H2_R1.H1 := by
  intro n x hx
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨z,w,h⟩
    by_cases hw : w = 0
    · subst w
      simp at h
      have hz : z ≠ 0 := by rintro rfl; simp at h; omega
      exact ⟨0,z,Nat.pos_of_ne_zero hz,by simp; omega⟩
    exact ⟨z,w,Nat.pos_of_ne_zero hw,by omega⟩
  · rintro ⟨z,w,_,h⟩
    exact ⟨z,w,by omega⟩
