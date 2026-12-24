import OMAReductions.R_oeis_a249061_R2_H2_R1

-- Credit: @vavo

private theorem twice (k : ℕ) : 2 * (k*(k+1)/2) = k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with h|h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · exact dvd_mul_of_dvd_right (by obtain ⟨j,hj⟩ := h; omega) _

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H2 := by
  intro n k p hp hk
  let r := if p ∣ n then 1 else 0
  have e : k ≡ r [MOD p^2] := hk
  have h : 2*(k*(k+1)/2) ≡ 2*(r*(r+1)/2) [MOD p^2] := by
    rw [twice, twice]
    exact e.mul (e.add_right 1)
  have eq : k*(k+1)/2 ≡ r*(r+1)/2 [MOD p] := by
    by_cases two : p = 2
    · subst p
      exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) h
    · apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes hp Nat.prime_two).mpr two)
      exact h.of_dvd (by rw [sq]; exact dvd_mul_right _ _)
  intro bad
  have div := ((eq.add_left n).dvd_iff (dvd_refl p)).mp bad
  by_cases a : p ∣ n
  · have d : p ∣ n+1 := by simpa [r,a] using div
    exact hp.not_dvd_one ((Nat.dvd_add_right a).mp d)
  · simp [r,a] at div
