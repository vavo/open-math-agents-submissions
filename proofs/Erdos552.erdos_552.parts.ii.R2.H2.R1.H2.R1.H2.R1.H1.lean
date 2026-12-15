import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H2.R1
-- Credit: @vavo

open scoped MatrixOrder

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n A h
  have ha : IsSelfAdjoint A := by
    change Matrix.conjTranspose A = A
    simpa using h.eq
  exact ⟨A⁺, A⁻, Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A),
    Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A),
    CFC.posPart_mul_negPart A, (CFC.posPart_sub_negPart A ha).symm⟩
