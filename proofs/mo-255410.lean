import OMAStatements.S_mo_255410

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  classical
  intro n b s hconv hsymm hvol
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv
      (by simpa only [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun] using hvol)
  exact ⟨x, x.2, fun h => hx (Subtype.ext h), hxs⟩
