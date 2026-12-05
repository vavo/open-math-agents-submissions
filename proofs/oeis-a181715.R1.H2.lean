import OMAReductions.R_oeis_a181715_R1

theorem OMA.solution : OMA.R_oeis_a181715_R1.H2 := by
  intro p hp hp3 hprime
  have hf := (Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)))
  rw [Nat.totient_prime hp] at hf
  have hm := (hf.mul_right (p - 1)).add_right 1
  rw [one_mul, Nat.sub_add_cancel hp.pos] at hm
  have hd := Nat.modEq_zero_iff_dvd.mp
    (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_rfl : p ∣ p)))
  have h₂ : 2 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ p - 1)
  have hle := Nat.mul_le_mul_right (p - 1) h₂
  rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
