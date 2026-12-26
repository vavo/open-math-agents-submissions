import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith

namespace Sparse
theorem factor {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b)
    (s : ∃ u v : ℕ, a*b = u^2 + v^2) : ∃ u v : ℕ, a = u^2 + v^2 := by
  rw [Nat.eq_sq_add_sq_iff] at s ⊢
  intro p hp hp4
  have f := Nat.prime_of_mem_primeFactors hp
  have d := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨f⟩
  have r := s p (Nat.mem_primeFactors.mpr ⟨f,dvd_mul_of_dvd_left d b,mul_ne_zero ha hb⟩) hp4
  have nd : ¬p ∣ b := by
    intro dp
    have t := Nat.dvd_gcd d dp
    rw [h.gcd_eq_one] at t
    exact f.not_dvd_one t
  rwa [padicValNat.mul ha hb, padicValNat.eq_zero_of_not_dvd nd, add_zero] at r

theorem axis {n x z w : ℕ} (hn : n%4=3) (hx : 4 ∣ x)
    (hpow : ∃ k : ℕ, x=4^k) (hs : n^2=x^2+z^2+w^2) : False := by
  have hl : x < n := by
    by_contra! h
    have hn' : n < x := by omega
    nlinarith
  have hu : (n-x)%4=3 := by omega
  have h : Nat.Coprime (n-x) (n+x) := by
    rw [show n+x=n-x+2*x by omega, Nat.coprime_self_add_right]
    obtain ⟨k,rfl⟩ := hpow
    have ho : Nat.Coprime (n-4^k) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    exact ho.mul_right ((show Nat.Coprime (n-4^k) 4 from ho.pow_right 2).pow_right k)
  have eq : (n-x)*(n+x)=z^2+w^2 := by
    have l := Nat.sub_add_cancel hl.le
    nlinarith [congrArg (fun m : ℕ => m^2) l]
  obtain ⟨a,b,r⟩ := factor (by omega) (by omega) h ⟨z,w,eq⟩
  have sq (t : ℕ) : t^2%4=0 ∨ t^2%4=1 := by
    rw [Nat.pow_mod t 2 4]
    have f : ∀ i : Fin 4, i.val^2%4=0 ∨ i.val^2%4=1 := by decide
    exact f ⟨_,Nat.mod_lt _ (by decide)⟩
  have sa := sq a
  have sb := sq b
  omega
end Sparse
#print axioms Sparse.axis
