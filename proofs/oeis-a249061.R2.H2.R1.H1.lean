import OMAReductions.R_oeis_a249061_R2_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H1 := by
  intro B r
  let S := (Finset.range (B+1)).filter Nat.Prime
  have prime (i : ℕ) (hi : i ∈ S) := (Finset.mem_filter.mp hi).2
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r (fun p => p^2) S
    (fun i hi => pow_ne_zero _ (prime i hi).ne_zero)
    (fun i hi j hj ne => (((Nat.coprime_primes (prime i hi) (prime j hj)).mpr ne).pow_left 2).pow_right 2)
  refine ⟨a + B.factorial^2, Nat.add_pos_right _ (pow_pos (Nat.factorial_pos _) _), ?_⟩
  intro p hp le
  have z : B.factorial^2 ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos le) 2)
  exact (z.add_left a).trans (ha p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩))
