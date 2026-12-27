import RiseBound
import Mathlib.Tactic.Linarith
namespace Rise
open Finset

theorem capacity {p h x z : ℕ} (hp : p.Prime) (div : p ∣ x)
    (L : List (Finset (ZMod p))) (zero : ∀ A ∈ L, 0 ∈ A)
    (realize : ∀ a ∈ sums L, ∃ S : Finset ℕ, S ⊆ Ico 1 h ∧
       (∀ i ∈ S, x.testBit i = false) ∧ ((∑ i ∈ S, 2^i : ℕ) : ZMod p) = a)
    (t : (targets p h x).Nonempty) (step : Beats x z) (bound : 2^h ≤ z) :
    2 + (L.map fun A => A.card - 1).sum ≤ p := by
  have card := card_pos.mpr t
  by_contra! above
  exact bound.not_gt (descent hp div le_rfl L zero realize t (by omega) step)

/-- The contribution of a pair of windows, from the free positions on the two sides. -/
theorem two_windows {a b m : ℕ} (room : 2*m ≤ a+b) :
    2*(2^m-1) ≤ (2^a-1)+(2^b-1) := by
  have mul : (2^m:ℕ)^2 ≤ 2^a*2^b := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sum : 2*2^m ≤ 2^a+2^b := by
    have sq : (2*2^m:ℕ)^2 ≤ (2^a+2^b)^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ mul).trans (by nlinarith [sq_nonneg ((2:ℤ)^a-2^b)])
    exact le_of_not_gt fun h => sq.not_gt (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  omega

theorem joint {p m : ℕ} (I : Finset ℕ) (f g : ℕ → ℕ)
    (room : ∀ i ∈ I, 2*m ≤ f i+g i)
    (left : 2 + ∑ i ∈ I, (2^(f i)-1) ≤ p)
    (right : 2 + ∑ i ∈ I, (2^(g i)-1) ≤ p) :
    2 + I.card*(2^m-1) ≤ p := by
  have sum := sum_le_sum (fun i hi => two_windows (room i hi))
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_left_comm] at sum
  omega

#print axioms capacity
#print axioms joint
end Rise
