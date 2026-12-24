import OMAReductions.R_oeis_a282561_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a282561

private theorem scaleInt (r : ℤ) : IsSquare (4*r) ↔ IsSquare r := by
  constructor
  · rintro ⟨s,hs⟩
    have hd : 2 ∣ s := by
      have h : 2 ∣ s*s := by omega
      rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at h
      by_contra bad
      rw [show s%2 = 1 by omega] at h
      norm_num at h
    obtain ⟨t,rfl⟩ := hd
    exact ⟨t,by nlinarith⟩
  · rintro ⟨s,rfl⟩
    exact ⟨2*s,by ring⟩

private theorem scaleNat (r : ℕ) : IsSquare (16*r) ↔ IsSquare r := by
  constructor
  · rintro ⟨s,hs⟩
    have hd : 4 ∣ s := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [sq s, ← hs]
      exact ⟨r,rfl⟩
    obtain ⟨t,rfl⟩ := hd
    exact ⟨t,by nlinarith⟩
  · rintro ⟨s,rfl⟩
    exact ⟨4*s,by ring⟩

theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H2 := by
  intro m x y z w
  unfold P
  push_cast
  rw [show (4*x)^2+(4*y)^2+(4*z)^2+(4*w)^2 = 16*(x^2+y^2+z^2+w^2) by ring,
    show 2*(4*(x : ℤ))-4*y = 4*(2*(x : ℤ)-y) by ring,
    show 4*(4*z)^2 + 724*(4*z)*(4*w) + (4*w)^2 = 16*(4*z^2 + 724*z*w + w^2) by ring,
    scaleInt, scaleNat, Nat.mul_right_inj (by decide : (16 : ℕ) ≠ 0)]
