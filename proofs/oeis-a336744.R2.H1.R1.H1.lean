import OMAReductions.R_oeis_a336744_R2_H1_R1

-- Credit: @vavo

open OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H1 := by
  intro b hb
  let k := b / 17
  rcases hb with h | h
  · rw [show b = 17*k+8 by unfold k; omega]
    apply cycle_of_digits _ (2*k+1) (9*k+5) (5*k+3) (3*k+2) <;> first | omega | ring
  · rw [show b = 17*k+15 by unfold k; omega]
    apply cycle_of_digits _ (10*k+9) (11*k+10) (13*k+12) (k+1) <;> first | omega | ring
