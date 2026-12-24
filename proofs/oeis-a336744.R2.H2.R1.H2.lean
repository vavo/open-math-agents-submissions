import OMAReductions.R_oeis_a336744_R2_H2_R1

-- Credit: @vavo

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H2 := by
  intro b hb
  rcases hb with h | h | h | h | ⟨j,t,rfl⟩
  · let k := b / 65
    rw [show b = 65*k+50 by unfold k; omega]
    refine ⟨53*k+41,31*k+24,58*k+45,9*k+7,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | ring
  · let k := b / 101
    rw [show b = 101*k+31 by unfold k; omega]
    refine ⟨25*k+8,53*k+17,34*k+11,37*k+12,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | ring
  · let k := b / 101
    rw [show b = 101*k+88 by unfold k; omega]
    refine ⟨65*k+57,57*k+50,74*k+65,33*k+29,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | ring
  · let k := b / 205
    rw [show b = 205*k+124 by unfold k; omega]
    refine ⟨74*k+45,133*k+81,113*k+69,49*k+30,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | ring
  · refine ⟨2*t+1, (8*j^3+20*j^2+22*j+9)*t+4*j^3+12*j^2+13*j+5,
      (4*j^2+8*j+5)*t+2*j^2+5*j+3, (4*j^2+4*j+3)*t+2*j^2+3*j+2,
      ?_,?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega
