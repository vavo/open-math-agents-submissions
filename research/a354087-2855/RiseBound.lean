import Period
namespace Rise

theorem rise_bound {x y k : ℕ} (step : Beats x y) (rise : x < y)
    (overlap : y &&& x = 1) (factor : 1 < y.gcd x)
    (g : 1 < (2^k + 1).gcd x) (hk : 2 ≤ k) : y < 2^(3*k+1) := by
  by_contra! hy
  have pos := Nat.two_pow_pos (3*k+1)
  have ny : y ≠ 0 := by omega
  have nx : x ≠ 0 := by
    intro eq
    rw [eq, Nat.and_zero] at overlap
    contradiction
  have big : 3*k < y.log2 := by
    by_contra! h
    have h' := (Nat.log2_lt ny).mp (show y.log2 < 3*k+1 by omega)
    omega
  have cap := Nat.log2_self_le ny
  have lt := Nat.lt_log2_self (n:=y)
  have bit := solid step cap g hk big
  have odd : x.testBit 0 = true := by
    have h := congrArg (fun v : ℕ => v.testBit 0) overlap
    simp at h
    simpa using h.2
  have off : x.testBit y.log2 = false := by
    have h := congrArg (fun v : ℕ => v.testBit y.log2) overlap
    have one : 1 < 2^y.log2 := Nat.one_lt_two_pow (by omega)
    simpa [Nat.testBit_log2 ny,Nat.testBit_lt_two_pow one] using h
  have small : x < 2^y.log2 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases hi.eq_or_lt with h | h
    · exact h ▸ off
    · exact Nat.testBit_lt_two_pow (rise.trans ((Nat.log2_lt ny).mp h))
  have lower := factor.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nx) (Nat.gcd_dvd_right y x))
  have on : x.testBit 1 = true := by
    rw [← bit x.log2 (by
      by_contra! z
      have b := (Nat.log2_lt nx).mp (show x.log2 < 1 by omega)
      norm_num at b
      omega) ((Nat.log2_lt nx).mpr small)]
    exact Nat.testBit_log2 nx
  have all : x = 2^y.log2 - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < y.log2
    · rw [decide_eq_true hi]
      by_cases iz : i = 0
      · exact iz ▸ odd
      exact (bit i (by omega) hi).trans on
    · rw [decide_eq_false hi]
      exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have rem : y % 2^y.log2 = 1 := by
    rwa [all,Nat.and_two_pow_sub_one_eq_mod] at overlap
  rw [pow_succ] at lt
  rw [Nat.mod_eq_sub_mod cap, Nat.mod_eq_of_lt (by omega : y - 2^y.log2 < 2^y.log2)] at rem
  have diff : y - x = 2 := by omega
  have dv := Nat.dvd_sub (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  rw [diff] at dv
  have eq := (Nat.dvd_prime Nat.prime_two).mp dv
  have two : 2 ∣ x := by
    rw [← eq.resolve_left factor.ne']
    exact Nat.gcd_dvd_right y x
  simp [Nat.mod_eq_zero_of_dvd two] at odd

#print axioms rise_bound
end Rise
