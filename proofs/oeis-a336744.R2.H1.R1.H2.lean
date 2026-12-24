import OMAReductions.R_oeis_a336744_R2_H1_R1

-- Credit: @vavo

open OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H2 := by
  intro b hb
  let k := b / 53
  rcases hb with h | h
  · rw [show b = 53*k+24 by unfold k; omega]
    apply cycle_of_digits _ (13*k+6) (34*k+16) (25*k+12) (8*k+4) <;> first | omega | ring
  · rw [show b = 53*k+42 by unfold k; omega]
    apply cycle_of_digits _ (20*k+16) (36*k+29) (32*k+26) (6*k+5) <;> first | omega | ring
