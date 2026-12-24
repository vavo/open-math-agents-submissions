import OMAReductions.R_oeis_a307792_R1_H1_R2_H3_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H3_R1.H2 := by
  intro f period u k a ha hu
  have unique (s i j : ℕ) (hi : i < 25*10^s) (hj : j < 25*10^s)
      (h : f i ≡ f j [MOD 2*10^(s+3)]) : i = j :=
    (period s i j |>.mp h).eq_of_lt_of_lt hi hj
  induction k generalizing a with
  | zero =>
    change (∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0) = a
    rw [Finset.sum_eq_single a]
    · exact if_pos hu
    · intro b hb ne
      exact if_neg fun e => ne (unique 0 b a (Finset.mem_range.mp hb) ha (e.trans hu.symm))
    · exact fun hn => (hn (Finset.mem_range.mpr ha)).elim
  | succ k ih =>
    let d := 25*10^k
    have hd : 0 < d := by unfold d; positivity
    have lim : 25*10^(k+1) = d*10 := by rw [pow_succ, ← mul_assoc]
    have low : f (a%d) ≡ 2*u [MOD 2*10^(k+3)] := by
      apply ((period k _ a).mpr (Nat.mod_modEq a d)).trans
      apply hu.of_dvd
      rw [show k+1+3 = k+3+1 by omega, pow_succ 10 (k+3), ← mul_assoc]
      exact Nat.dvd_mul_right _ 10
    have prev := ih (a%d) (Nat.mod_lt a hd) low
    have hq : a/d < 10 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [lim, mul_comm] at ha; exact ha)
    have eq := Nat.mod_add_div a d
    dsimp only at prev ⊢
    rw [prev, Finset.sum_eq_single (a/d)]
    · change (if f (a%d + d*(a/d)) ≡ 2*u [MOD 2*10^(k+4)] then a%d + d*(a/d) else 0) = a
      rw [eq, if_pos hu]
    · intro b hb ne
      apply if_neg
      intro e
      have bound : a%d + d*b < 25*10^(k+1) := by
        rw [lim]
        have h := Nat.mul_le_mul_left d (show b+1 ≤ 10 from Finset.mem_range.mp hb)
        rw [Nat.mul_succ] at h
        have := Nat.mod_lt a hd
        omega
      have he := unique (k+1) _ a bound ha (e.trans hu.symm)
      exact ne (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (he.trans eq.symm)))
    · exact fun hn => (hn (Finset.mem_range.mpr hq)).elim
