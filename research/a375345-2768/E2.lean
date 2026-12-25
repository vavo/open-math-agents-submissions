import Filter
namespace OMA.S_oeis_a375345

theorem exclusion_last {n i a m u v b k : ℕ} (hi : i < n)
    (clock : n-i = a+m*u) (decomp : a+m*u = 2^v*b)
    (deny : ∀ h, h ∣ b → h%2=1 → viable a m (h+2) k = false) :
    total n i ≠ 3*(n-(i+1))+2 := by
  intro eq
  cases i with
  | zero =>
    have st : total n 0 = n+(n-1) := rfl
    omega
  | succ i =>
    obtain ⟨odd,dv,_,back⟩ := one_back (d:=0) hi rfl (by omega)
    have cop : Nat.Coprime (jump n i) 2 := by
      rw [Nat.coprime_two_right]
      exact Nat.odd_iff.mpr odd
    have mult : jump n i ∣ 2^v*b := by
      rw [← decomp,← clock]
      exact Nat.gcd_dvd_right _ _
    have small := (cop.pow_right v).dvd_of_dvd_mul_left mult
    have pass := necessary k (i:=i) (d:=jump n i+2) (by omega : i<n) clock (by omega)
    rw [deny _ small odd] at pass
    contradiction

set_option maxRecDepth 8000 in
theorem reject_three :
    viable 96 1365 3 6 = false ∧ viable 96 1365 5 6 = false := by decide +kernel

lemma period (s b u : ℕ) : ∃ v, 2^(s+12*u)*b = 2^s*b + 1365*v := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨3*(2^s*b)+4096*v,?_⟩
    rw [show s+12*(u+1) = 12+(s+12*u) by omega,pow_add,Nat.mul_assoc,h]
    omega

theorem offset_two {n i : ℕ} (hi : i < n) (u : ℕ)
    (clk : n-i = 2^(8+12*u) ∨ n-i = 2^(5+12*u)*3) :
    total n i ≠ 3*(n-(i+1))+2 := by
  rcases clk with c|c
  · obtain ⟨v,eq⟩ := period 8 1 u
    apply exclusion_last (k:=4) hi (by simpa using c.trans (by simpa using eq) :
      n-i = 256+1365*v) eq.symm
    intro h dvd _
    rw [Nat.eq_one_of_dvd_one dvd]
    decide +kernel
  · obtain ⟨v,eq⟩ := period 5 3 u
    apply exclusion_last (k:=6) hi (c.trans eq) eq.symm
    intro h dvd _
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd with e|e
    · rw [e];exact reject_three.1
    · rw [e];exact reject_three.2

#print axioms exclusion_last
#print axioms offset_two
end OMA.S_oeis_a375345
