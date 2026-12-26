import Quartic
import Gap

namespace Quartic

lemma large {q t : ℤ} (hq : 1000 ≤ q) (ht : 1 ≤ t)
    (dv : q+1 ∣ F t) (ne : F t ≠ 0) : 10 ≤ t ∧ q < t^4 := by
  have sz : q+1 ≤ |F t| :=
    Int.le_of_dvd (abs_pos.mpr ne) (by
      rcases le_total 0 (F t) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg])
  have lb : 10 ≤ t := by
    by_contra! h
    have cases : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [F] at sz <;> omega
  refine ⟨lb, ?_⟩
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ t=10+z := ⟨t-10,by omega,by omega⟩
  have pos : 0 ≤ F (10+z) := by unfold F; ring_nf; positivity
  have hi : 0 ≤ (10+z)^4 - F (10+z) := by unfold F; ring_nf; positivity
  rw [abs_of_nonneg pos] at sz
  omega

open ArithmeticFunction in
theorem growth {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (bound : 1000 ≤ q)
    (h : p^2*q*Nat.totient (p^2*q) ≡ 2 [MOD sigma 1 (p^2*q)]) : p^8 < 81*q^7 := by
  obtain ⟨k,hk⟩ := eqn hp hq ne h
  obtain ⟨t,eq,dv,nt⟩ := reduce _ _ _ hk
  have ppos : (0:ℤ) < p := by exact_mod_cast hp.pos
  have qpos : (0:ℤ) < q := by omega
  have ht : 1 ≤ t := by
    by_contra! le
    have := mul_nonpos_of_nonpos_of_nonneg (show t ≤ 0 by omega)
      (show 0 ≤ (p:ℤ)^2+p+1 by positivity)
    nlinarith
  obtain ⟨lb,lt⟩ := large (by omega : 1000 ≤ (q:ℤ)) ht dv nt
  have up : t*(p:ℤ)^2 ≤ 3*(q:ℤ)^2 := by nlinarith
  have pw := pow_le_pow_left₀ (show 0 ≤ t*(p:ℤ)^2 by positivity) up 4
  have fin : (q:ℤ)*p^8 < q*(81*(q:ℤ)^7) := by
    linarith only [pw,mul_lt_mul_of_pos_right lt (show 0 < (p:ℤ)^8 by positivity)]
  exact_mod_cast (lt_of_mul_lt_mul_left fin qpos.le)
#print axioms growth
end Quartic
