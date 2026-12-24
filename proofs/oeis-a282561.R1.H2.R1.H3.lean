import OMAReductions.R_oeis_a282561_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a282561

theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H3 := by
  intro n x y v hv hs hn one
  unfold a at one
  obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp one
  have h₁ : P n x y v 0 := by
    refine ⟨by simpa using hn.symm, hs, 2*v, ?_⟩
    ring
  have h₂ : P n x y 0 v := by
    refine ⟨by simpa using hn.symm, hs, v, ?_⟩
    ring
  have uniq : ∀ z w, P n x y z w → (x,y,z,w) = u := by
    intro z w h
    apply Set.mem_singleton_iff.mp
    rw [← hu]
    exact h
  have he := (uniq v 0 h₁).trans (uniq 0 v h₂).symm
  exact hv.ne' (congrArg (fun r => r.2.2.1) he)
