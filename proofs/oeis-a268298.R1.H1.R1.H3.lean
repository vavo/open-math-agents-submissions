import OMAReductions.R_oeis_a268298_R1_H1_R1

-- Credit: @vavo

private lemma geometricBound (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    0 < ∑ i ∈ Finset.range (k+1), q^i ∧
    ∑ i ∈ Finset.range (k+1), q^i < 2*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (q^k) hq
    omega

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H3 := by
  intro p L hp hL hlt
  rw [Nat.sum_divisors hL.ne', Prime.dvd_finsetProd_iff hp.prime]
  rintro ⟨q, hq, hd⟩
  have h := geometricBound q (Nat.prime_of_mem_primeFactors hq).two_le (L.factorization q)
  have he := Nat.le_of_dvd hL (Nat.ordProj_dvd L q)
  change q ^ L.factorization q ≤ L at he
  have := Nat.le_of_dvd h.1 hd
  omega
