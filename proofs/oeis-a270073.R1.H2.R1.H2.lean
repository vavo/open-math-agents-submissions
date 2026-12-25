import OMAReductions.R_oeis_a270073_R1_H2_R1

-- Credit: @vavo

private lemma extractSquare (n : ℕ) (hn : 0 < n) :
    ∃ m q : ℕ, 0 < m ∧ Squarefree m ∧ q^2 * m = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n,1,hn,hs,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hdiv⟩ := hs
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega,mul_zero] at hk
      omega
    have hp2 : 1 < p*p := by nlinarith [hp.two_le]
    have hl : k < n := by rw [hk]; nlinarith [Nat.mul_le_mul_right k (show 2 ≤ p*p by omega)]
    obtain ⟨m,q,hm,hsm,eq⟩ := ih k hl hk0
    refine ⟨m,p*q,hm,hsm,?_⟩
    rw [hk,← eq]
    ring

theorem OMA.solution : OMA.R_oeis_a270073_R1_H2_R1.H2 := by
  intro n hn
  obtain ⟨m,q,hm,hsm,eq⟩ := extractSquare n hn
  refine ⟨m,q,hm,hsm,eq,?_⟩
  rintro ⟨x,y,z,w,hxy,hw,he,k,hk⟩
  refine ⟨q*x,q*y,q*z,(q:ℤ)*w,Nat.mul_le_mul_left _ hxy,?_,?_,(q:ℤ)*k,?_⟩
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg q)
  · rw [← eq]
    push_cast
    rw [he]
    ring
  · push_cast
    calc
      _ = (q:ℤ)^2 * (x*y + 2*(z:ℤ)*w) := by ring
      _ = _ := by rw [hk]; ring
