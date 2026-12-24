import OMAReductions.R_oeis_a336744_R2_H1_R1

-- Credit: @vavo

open OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H3 := by
  rintro b ⟨j, rfl | rfl⟩
  · apply cycle_of_digits _ ((j+1)*(j+2)) (j^2) (j^2+j) ((j+2)^2) <;> ring_nf <;> omega
  · apply cycle_of_digits _ (3*j^2+3*j+2) (3*j^2+12*j+17) (3*j^2+9*j+8) (3*j^2+5) <;>
      ring_nf <;> omega
