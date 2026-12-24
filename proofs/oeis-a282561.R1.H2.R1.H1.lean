import OMAReductions.R_oeis_a282561_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a282561

private theorem residues (x : ℕ) :
    (x^2 % 16 = 0 ∧ 4 ∣ x) ∨ (x^2 % 16 = 4 ∧ x % 4 = 2) ∨
    x^2 % 16 = 1 ∨ x^2 % 16 = 9 := by
  rw [Nat.pow_mod x]
  have h := Nat.mod_lt x (by decide : 0 < 16)
  generalize he : x % 16 = y at *
  interval_cases y <;> norm_num <;> omega

private theorem square (z : ℤ) : z*z % 4 = 0 ∨ z*z % 4 = 1 := by
  rw [Int.mul_emod]
  have hl := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
  generalize z % 4 = r at *
  interval_cases r <;> decide

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H1 := by
  rintro m x y z w ⟨h,⟨s,hs⟩,_⟩
  have ha := residues x
  have hb := residues y
  have hc := residues z
  have hd := residues w
  have he := square s
  omega
