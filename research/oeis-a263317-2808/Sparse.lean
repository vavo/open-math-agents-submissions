import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace SquareRatio

/-- Among the prime divisors of a nonzero cross difference d,
at most one can exceed b once we remove a common factor g. -/
theorem uniqueLarge {p q d g b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : ¬ p ∣ g) (qg : ¬ q ∣ g)
    (bp : b ≤ p) (bq : b ≤ q) (gd : g ∣ d) (hd : 0 < d)
    (small : d < g * (b*b)) (pd : p ∣ d) (qd : q ∣ d) : p = q := by
  obtain ⟨m,rfl⟩ := gd
  have pm := (hp.dvd_mul.mp pd).resolve_left pg
  have qm := (hq.dvd_mul.mp qd).resolve_left qg
  by_contra ne
  obtain ⟨a,rfl⟩ := pm
  have qa := (hq.dvd_mul.mp qm).resolve_left (fun h => ne ((hp.dvd_iff_eq hq.ne_one).mp h))
  have pos : 0 < a := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hd
  exact (not_lt_of_ge (Nat.mul_le_mul_left g
    (Nat.mul_le_mul bp (bq.trans (Nat.le_of_dvd pos qa))))) small

/-- Numerator over 4860 for the fraction of reduced classes
avoiding the marked subset of 3,7,13,19,31. -/
def avoid (x : ℕ) : ℕ :=
  (if x.testBit 0 then 1 else 2) * (if x.testBit 1 then 2 else 3) *
  (if x.testBit 2 then 5 else 6) * (if x.testBit 3 then 8 else 9) *
  (if x.testBit 4 then 14 else 15)

theorem partition : ∀ i : Fin 32, 100 * avoid i.val < 49 * 4860 ∨
    100 * avoid (31-i.val) < 49 * 4860 := by decide +kernel
end SquareRatio
