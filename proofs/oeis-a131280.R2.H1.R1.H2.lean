import OMAReductions.R_oeis_a131280_R2_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H2 := by
  intro B p z
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    using Fintype.prod_sum (fun (_ : Fin 7) (i : Fin B) => z^(p i))
