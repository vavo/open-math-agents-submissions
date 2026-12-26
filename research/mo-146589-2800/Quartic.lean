import Actual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
open ArithmeticFunction
namespace Quartic
def F (t : ℤ) := t^4 - 20*t^3 + 180*t^2 - 960*t + 1712

theorem eqn {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (h : p^2*q*Nat.totient (p^2*q) ≡ 2 [MOD sigma 1 (p^2*q)]) :
    ∃ k : ℤ, (p:ℤ)^3*(p-1:ℤ)*q*(q-1:ℤ)-2 =
      k*((p:ℤ)^2+p+1)*((q:ℤ)+1) := by
  have co : Nat.Coprime (p^2) q :=
    ((Nat.coprime_primes hp hq).mpr ne).pow_left _
  have sq : sigma 1 q = q+1 := by
    have e : sigma 1 (q^1) = ∑ k ∈ Finset.range (1+1), q ^ k := sigma_one_apply_prime_pow hq
    simpa [Finset.sum_range_succ, add_comm] using e
  rw [Nat.totient_mul co, Nat.totient_prime_pow_succ hp 1, Nat.totient_prime hq,
    isMultiplicative_sigma.map_mul_of_coprime co, Actual.sigmasq hp, sq] at h
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h.symm
  push_cast [Nat.cast_sub hp.one_le,Nat.cast_sub hq.one_le] at hk
  refine ⟨k, ?_⟩
  convert hk using 1 <;> ring

lemma nonzero (t : ℤ) : F t ≠ 0 := by
  intro h
  unfold F at h
  obtain ⟨a, ha⟩ : ∃ a : ℤ, t = 3*a ∨ t = 3*a+1 ∨ t = 3*a+2 :=
    ⟨t / 3, by omega⟩
  rcases ha with rfl | rfl | rfl <;> ring_nf at h <;> omega

lemma reduce (p q k : ℤ)
    (h : p^3*(p-1)*q*(q-1)-2 = k*(p^2+p+1)*(q+1)) :
    ∃ t : ℤ, t*(p^2+p+1) = 3*q*(q-1)+2*p+4 ∧ (q+1) ∣ F t ∧ F t ≠ 0 := by
  let c := p^3-3*p+3
  let t := c*q*(q-1)-(p+2)*k*(q+1)
  refine ⟨t, ?_, ?_, nonzero t⟩
  · unfold t c
    linear_combination (p+2)*h
  have h1 : q+1 ∣ 2*(p^4-p^3-1) := by
    refine ⟨k*(p^2+p+1)-p^3*(p-1)*(q-2), ?_⟩
    linear_combination h
  have h2 : q+1 ∣ F (2*c) := by
    apply dvd_trans h1
    refine ⟨296-288*p-648*p^2+232*p^3+368*p^4-72*p^5-88*p^6+8*p^7+8*p^8, ?_⟩
    unfold F c
    ring
  have et : t-2*c = (q+1)*(c*(q-2)-(p+2)*k) := by unfold t; ring
  have ht : q+1 ∣ F t - F (2*c) := by
    apply dvd_trans (show q+1 ∣ t-2*c from ⟨_,et⟩)
    refine ⟨t^3+t^2*(2*c)+t*(2*c)^2+(2*c)^3-20*(t^2+t*(2*c)+(2*c)^2)+180*(t+2*c)-960, ?_⟩
    unfold F
    ring
  exact (dvd_sub_left h2).mp ht
#print axioms reduce
end Quartic
