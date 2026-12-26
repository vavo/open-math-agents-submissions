import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
open ArithmeticFunction
namespace Actual
lemma sigmasq {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

theorem equation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (h : (p^2*q^2)*Nat.totient (p^2*q^2) ≡ 2 [MOD sigma 1 (p^2*q^2)]) :
    ∃ k : ℤ, ((p:ℤ)*q)^3*(p-1:ℤ)*(q-1:ℤ)-2 =
      k*((p:ℤ)^2+p+1)*((q:ℤ)^2+q+1) := by
  have co : Nat.Coprime (p^2) (q^2) :=
    ((Nat.coprime_primes hp hq).mpr neq).pow _ _
  rw [Nat.totient_mul co, Nat.totient_prime_pow_succ hp 1, Nat.totient_prime_pow_succ hq 1,
    isMultiplicative_sigma.map_mul_of_coprime co, sigmasq hp, sigmasq hq] at h
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h.symm
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] at hk
  refine ⟨k, ?_⟩
  convert hk using 1 <;> ring
#print axioms equation
end Actual
