import OMAReductions.R_mo_365570_R1

-- Credit: @vavo
open OMA.S_mo_365570

theorem OMA.solution : OMA.R_mo_365570_R1.H2 := by
  intro l a r i j ha h
  obtain ⟨hij,hr,inside,after⟩ := h
  have low : staircase l j ≤ betaSeq a i - r := by
    by_cases hn : j.val + 1 < l
    · have e := after ⟨j.val + 1, hn⟩ (Nat.lt_succ_self _)
      simp only [betaSeq, staircase] at e ⊢
      omega
    · unfold staircase
      omega
  have dec (x y : Fin l) (hxy : x < y) : betaSeq a y < betaSeq a x := by
    have := ha x y hxy.le
    unfold betaSeq staircase
    omega
  have formula (k : Fin l) : betaSeq (removeRimHook a r i j) k =
      if h : i ≤ k ∧ k < j then betaSeq a ⟨k.val + 1, Nat.lt_of_le_of_lt h.2 j.isLt⟩
      else if k = j then betaSeq a i - r else betaSeq a k := by
    simp only [betaSeq, removeRimHook]
    split
    · rename_i hk
      have ej := inside j (lt_of_le_of_lt hk.1 hk.2) le_rfl
      have hj := ha ⟨k.val + 1, by omega⟩ j (Nat.succ_le_of_lt hk.2)
      simp only [betaSeq, staircase] at ej low ⊢
      omega
    · split
      · subst k
        unfold betaSeq at low
        omega
      · rfl
  refine ⟨?_,formula⟩
  intro x y hxy
  rcases hxy.eq_or_lt with e | lt
  · exact e ▸ le_rfl
  have strict : StrictAnti (betaSeq (removeRimHook a r i j)) := by
    intro u v huv
    rw [formula, formula]
    split_ifs <;> first
      | apply dec; simp only [Fin.lt_def]; omega
      | apply inside <;> simp only [Fin.lt_def, Fin.le_def] <;> omega
      | apply after; omega
      | exact lt_of_le_of_lt (Nat.sub_le _ _) (dec _ _ (by omega))
      | omega
  have step (k m : Fin l) (hm : m.val = k.val + 1) :
      removeRimHook a r i j m ≤ removeRimHook a r i j k := by
    have := strict (show k < m by omega)
    unfold betaSeq staircase at this
    omega
  clear strict hxy
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    let z : Fin l := ⟨y.val - 1, by omega⟩
    have hz : z.val = y.val - 1 := rfl
    apply (step z y (by omega)).trans
    by_cases eq : x = z
    · rw [eq]
    exact ih z (by omega) (by omega)
