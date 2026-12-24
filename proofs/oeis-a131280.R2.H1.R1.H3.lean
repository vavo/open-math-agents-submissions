import OMAReductions.R_oeis_a131280_R2_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H3 := by
  intro N n s hn hs z hz
  let r := z^(N-n+s)
  have term (t : ℕ) : (z^t)^(N-n)*(z^t)^s = r^t := by
    rw [← pow_add, ← pow_mul, mul_comm, pow_mul]
  simp_rw [term]
  split
  · next h =>
      have e : r = 1 := by unfold r; rw [h,Nat.sub_add_cancel hn.le,hz.pow_eq_one]
      simp [e]
  · next ne =>
      have h : r ≠ 1 := by
        intro e
        obtain ⟨a,ha⟩ := (hz.pow_eq_one_iff_dvd _).mp e
        rcases a with _|_|a
        · simp at ha; omega
        · simp at ha; omega
        · rw [Nat.mul_succ, Nat.mul_succ] at ha
          omega
      have eq : r^N = 1 := by
        unfold r
        rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
      exact (mul_eq_zero.mp ((geom_sum_mul r N).trans (sub_eq_zero.mpr eq))).resolve_right
        (sub_ne_zero.mpr h)
