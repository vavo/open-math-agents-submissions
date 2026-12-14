import OMAReductions.R_mo_161149_R1

open OMA.S_mo_161149

theorem OMA.solution : OMA.R_mo_161149_R1.H1 := by
  classical
  intro k U hU hk
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have h := hW.mem_nhds (show k.val ∈ W from hk)
  simp only [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, s, hs, hsub⟩ := h
  let J := insert (NS 0) I
  have hJ : J.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let N := J.inf' hJ id
  refine ⟨N, ?_⟩
  intro t heq
  change t.val N = k.val N at heq
  apply hsub
  intro i hi
  have hNi : N ≤ i := Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi))
  have he : t.val i = k.val i := by
    rw [← t.property hNi, ← k.property hNi, heq]
  rw [he]
  exact mem_of_mem_nhds (hs i)
