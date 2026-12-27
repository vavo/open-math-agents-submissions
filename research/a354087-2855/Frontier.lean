import RiseBound
namespace Rise

def Rougher (b x : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ b < q

-- Adapted from the leading-bit test in Cameron-Lyons' A354087 R2.
theorem divisor_cap {x y d : ℕ} (hx : 1 < x) (hd : 1 < d) (dx : d ∣ x)
    (odd : d % 2 = 1) (step : Beats x y) : y ≤ d * 2^x.log2 := by
  have nx : x ≠ 0 := by omega
  have k : 0 < x.log2 := by
    by_contra! h
    have l := Nat.lt_log2_self (n:=x)
    rw [show x.log2 = 0 by omega] at l
    norm_num at l
    omega
  have eq : (d*2^x.log2) &&& x = 2^x.log2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i x.log2 with lt|rfl'|gt
    · simp [lt.not_ge,lt.ne']
    · subst i
      simp [Nat.testBit_log2 nx,Nat.testBit_zero,odd]
    · simp [Nat.testBit_eq_false_of_lt ((Nat.log2_lt nx).mp gt),gt.ne]
  by_contra! low
  have e := Nat.mul_pos (by omega : 0 < d) (Nat.two_pow_pos x.log2)
  have div := Nat.dvd_gcd (dvd_mul_right d (2^x.log2)) dx
  apply step _ low e (dvd_mul_of_dvd_right (dvd_pow_self 2 k.ne') _)
    (hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ e) div))
  rw [eq,count_power]

theorem cross {x y b : ℕ} (hx : 1 < x) (odd : x%2=1) (step : Beats x y)
    (both : 1 < y.gcd x) (hy : 0 < y)
    (old : ¬ Rougher b x) (fresh : Rougher b y) :
    ¬ x.Prime ∧ b < 2^x.log2 ∧
    ∀ q : ℕ, q.Prime → q ∣ y → b < q → q < 2^x.log2 := by
  let d := y.gcd x
  have dx : d ∣ x := Nat.gcd_dvd_right ..
  have od : d%2 = 1 := by
    by_contra n
    have ev : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (ev.trans dx)
    omega
  have cap := divisor_cap hx both dx od step
  have all : ∀ q : ℕ, q.Prime → q ∣ y → b < q → q < 2^x.log2 := by
    intro q pr qy big
    have no : ¬ q ∣ d := fun m => old ⟨q,pr,m.trans dx,big⟩
    have dy : d ∣ y := Nat.gcd_dvd_left ..
    have dv := (pr.coprime_iff_not_dvd.mpr no).mul_dvd_of_dvd_of_dvd qy dy
    have le := (Nat.le_of_dvd hy dv).trans cap
    rw [mul_comm q] at le
    have h : q ≤ 2^x.log2 := Nat.le_of_mul_le_mul_left le (by omega)
    refine h.lt_of_ne ?_
    intro eq
    have qt : q ∣ 2 := pr.dvd_of_dvd_pow (dvd_of_eq eq)
    have two := (Nat.dvd_prime Nat.prime_two).mp qt
    have large := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    obtain ⟨p,pp,pd⟩ := large
    have small : p ≤ b := le_of_not_gt fun gt => old ⟨p,pp,pd,gt⟩
    have := pp.two_le
    have := pr.two_le
    omega
  obtain ⟨q,hq,qd,bq⟩ := fresh
  have less := bq.trans (all q hq qd bq)
  exact ⟨fun xp => old ⟨x,xp,dvd_refl _,less.trans_le (Nat.log2_self_le (by omega))⟩,less,all⟩

#print axioms cross
end Rise
