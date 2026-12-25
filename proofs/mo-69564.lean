import OMAStatements.S_mo_69564

-- Credit: @vavo
theorem OMA.solution : type_of% @OMA.S_mo_69564.main := by
  intro K _ n hn w
  constructor
  · rintro ⟨h, j, hj, hne⟩
    have same (i : ℕ) (hi : i < n) : w i = w 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have e := sub_eq_zero.mp (h i (by omega))
        rw [Nat.mod_eq_of_lt hi] at e
        exact e.symm.trans (ih (by omega))
    exact ⟨w 0, by rw [← same j hj]; exact hne, same⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨?_, 0, by omega, ?_⟩
    · intro i hi
      rw [h i hi, h _ (Nat.mod_lt _ (by omega)), sub_self]
    · rwa [h 0 (by omega)]
