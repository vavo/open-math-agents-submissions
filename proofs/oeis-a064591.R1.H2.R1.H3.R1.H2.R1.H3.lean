import OMAReductions.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1

-- Credit: @vavo

open Finset ArithmeticFunction

private lemma shiftSum (p n : ℕ) :
    p * (∑ i ∈ range n, p^i) + 1 = (∑ i ∈ range n, p^i) + p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [ih]

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro p e m N U hp he hm hu hn h
  rw [sigma_one_apply_prime_pow hp] at h
  have hs : p^e + 1 ≤ ∑ i ∈ range (e+1), p^i := by
    rw [sum_range_succ]
    have one := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ range e by simp; omega)
    rw [pow_zero] at one
    omega
  have lt : N < m := by
    by_contra! hle
    nlinarith only [h, hn, Nat.mul_le_mul_right (N+U) hs, Nat.mul_le_mul_left (p^e) hle]
  have sh := shiftSum p (e+1)
  rw [pow_succ] at sh
  have eq : p^e*(m+U+p*N) = p^e*(p*m) + (N+p*U) := by
    nlinarith only [h, congrArg (fun x => p*x) h, congrArg (fun x => x*(N+U)) sh]
  have dp := dvd_pow_self p (show e ≠ 0 by omega)
  have dv : p ∣ N+p*U := by
    rw [Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dp (p*m)), ← eq]
    exact dvd_mul_of_dvd_left dp _
  have bound : p*m < m+U+p*N := by
    by_contra! hu'
    have := Nat.mul_le_mul_left (p^e) hu'
    omega
  have sub : p*(m-N)+p*N = p*m := by rw [← mul_add, Nat.sub_add_cancel lt.le]
  refine ⟨lt, (Nat.dvd_add_iff_left (dvd_mul_right p U)).mpr dv, by omega, ?_⟩
  rw [show m+U-p*(m-N) = m+U+p*N-p*m by omega, Nat.mul_sub, eq]
  omega
