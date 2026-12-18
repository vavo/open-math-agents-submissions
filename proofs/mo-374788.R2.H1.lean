import OMAReductions.R_mo_374788_R2

-- Credit: @vavo
open OMA.S_mo_374788

private lemma admissible (q m : ℕ) :
    q ∣ 2 ^ m - 1 ↔ (2 : ZMod q) ^ m = 1 := by
  have h : 1 ≤ (2 : ℕ) ^ m := by exact Nat.one_le_pow' m 1
  rw [← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

theorem OMA.solution : OMA.R_mo_374788_R2.H1 := by
  rintro (_ | n) hk
  · omega
  let q : ℕ := 3 ^ (n + 1)
  have oddq : Odd q := (by decide : Odd (3 : ℕ)).pow
  have idx : 2 * ((q - 1) / 2) + 1 = q := by
    obtain ⟨j,hj⟩ := oddq
    omega
  have ord : orderOf ((2 : ZMod q) ^ 2) = 3 ^ n := by
    rw [show (2 : ZMod q) ^ 2 = 1 + ((3 : ℕ) : ZMod q) by push_cast; ring]
    exact ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide) n
  change a ((q - 1) / 2) = 2 * 3 ^ n
  unfold a
  rw [idx]
  let S := {m : ℕ | 1 ≤ m ∧ q ∣ 2 ^ m - 1}
  have hit : 2 * 3 ^ n ∈ S := by
    refine ⟨by exact Nat.succ_le_of_lt (by positivity), (admissible _ _).mpr ?_⟩
    rw [pow_mul, ← ord, pow_orderOf_eq_one]
  apply le_antisymm (Nat.sInf_le hit)
  obtain ⟨hm, hd⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hit⟩)
  have h3 : 3 ∣ q := by unfold q; rw [pow_succ']; exact dvd_mul_right _ _
  have even : 2 ∣ sInf S := by
    have h : (2 : ZMod 3) ^ sInf S = 1 := (admissible _ _).mp (dvd_trans h3 hd)
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have o : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    simpa only [o] using orderOf_dvd_of_pow_eq_one h
  obtain ⟨j,hj⟩ := even
  have h := (admissible q (sInf S)).mp hd
  rw [hj, pow_mul] at h
  have div := orderOf_dvd_of_pow_eq_one h
  rw [ord] at div
  change 2 * 3 ^ n ≤ sInf S
  rw [hj]
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) div)
