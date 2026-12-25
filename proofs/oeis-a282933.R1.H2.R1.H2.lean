import OMAReductions.R_oeis_a282933_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a282933_R1_H2_R1.H2 := by
  intro y z hy
  constructor
  · rintro ⟨k,hk⟩
    let u := |k|
    have hu : u^2 = 8*y^2 - 8*y*z + 9*z^2 := by
      rw [hk]
      unfold u
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h, sq]
      · rw [abs_of_nonpos h]; ring
    have hpos : 0 < 6*(u-3*z)+8*y := by
      have hn : 0 ≤ u := abs_nonneg _
      by_contra! h
      have hh : (6*u)^2 ≤ (18*z-8*y)^2 :=
        pow_le_pow_left₀ (by omega) (by omega) _
      nlinarith only [hh,hu,show 0 < y*y from mul_pos hy hy]
    exact ⟨u-3*z,y,6*(u-3*z)+8*y,hpos,by ring,by nlinarith only [hu]⟩
  · rintro ⟨a,b,d,hd,he,hf⟩
    let s := 3*(8*b^2-a^2)+a*(6*a+8*b)
    have hh : d^2 * (8*y^2 - 8*y*z + 9*z^2) = s^2 := by
      calc
        _ = 8*(d*y)^2 - 8*(d*y)*(d*z) + 9*(d*z)^2 := by ring
        _ = _ := by rw [he,hf]; unfold s; ring
    have dvd : d ∣ s := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : (2:ℕ) ≠ 0)).mp ⟨_, hh.symm⟩
    obtain ⟨k,hk⟩ := dvd
    rw [hk,mul_pow] at hh
    exact ⟨k, by rw [← sq]; exact mul_left_cancel₀ (pow_ne_zero _ hd.ne') hh⟩
