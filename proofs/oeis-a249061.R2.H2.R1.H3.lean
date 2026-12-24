import OMAReductions.R_oeis_a249061_R2_H2_R1

-- Credit: @vavo

private theorem twice (k : ℕ) : 2 * (k*(k+1)/2) = k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with h|h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · exact dvd_mul_of_dvd_right (by obtain ⟨j,hj⟩ := h; omega) _

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H3 := by
  intro n k M hk hm
  let t := (k-1) % (2*M) + 1
  have lo := Nat.mod_lt (k-1) (show 0 < 2*M by omega)
  have le := Nat.mod_le (k-1) (2*M)
  refine ⟨t, Finset.mem_Icc.mpr ⟨by unfold t; omega,by unfold t; omega⟩,by unfold t; omega,?_⟩
  intro p hp
  have e : t ≡ k [MOD 2*p] := by
    have h := ((Nat.mod_modEq (k-1) (2*M)).add_right 1).of_dvd (Nat.mul_dvd_mul_left 2 hp)
    rw [Nat.sub_add_cancel hk] at h
    exact h
  have eq : t*(t+1)/2 ≡ k*(k+1)/2 [MOD p] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [twice, twice]
    exact e.mul (e.add_right 1)
  exact (eq.add_left n).dvd_iff (dvd_refl p)
