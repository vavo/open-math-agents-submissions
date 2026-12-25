import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace SpiralEnergy
open Finset

def pair (x y : ℕ) : ℤ :=
  2 * ((x : ℤ) + y) + if x = 1 ∧ y = 0 then 1 else 0

def cost (t : ℕ) : ℤ :=
  pair (t%2) (t/4%2) + pair (t/2%2) (t/8%2)

def charge : ℕ → ℕ → ℤ
  | 0,_ => 0
  | m+1,v => charge m (v/16) + cost (v%16)

def gap (m v : ℕ) : ℤ := 9*m - 2*charge m v

lemma zero_mean : ∑ i ∈ range 16, (9-2*cost i) = 0 := by decide
lemma variance : ∑ i ∈ range 16, (9-2*cost i)^2 = 280 := by decide

lemma split (f : ℕ → ℤ) (n : ℕ) :
    ∑ v ∈ range (n*16), f v = ∑ t ∈ range n, ∑ i ∈ range 16, f (16*t+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ n, Nat.mul_comm n 16]

lemma step (m t : ℕ) :
    ∑ i ∈ range 16, gap (m+1) (16*t+i)^2 = 16 * gap m t ^ 2 + 280 := by
  have e (i : ℕ) (hi : i ∈ range 16) :
      gap (m+1) (16*t+i)^2 =
        gap m t ^ 2 + 2*gap m t * (9-2*cost i) + (9-2*cost i)^2 := by
    have b := mem_range.mp hi
    unfold gap
    rw [charge, Nat.mul_add_div (by decide : 16 > 0), Nat.div_eq_of_lt b,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt b]
    push_cast
    ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, zero_mean,
    variance, sum_const, card_range]
  simp

theorem energy (m : ℕ) :
    2 * ∑ v ∈ range (16^m), gap m v ^ 2 = 35 * m * (16:ℤ)^m := by
  induction m with
  | zero => simp [gap, charge]
  | succ m ih =>
    rw [pow_succ, split]
    simp_rw [step]
    rw [sum_add_distrib, ← mul_sum,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [pow_succ, mul_add, mul_left_comm (2 : ℤ) 16, ih]
    ring

theorem sparse {m : ℕ} (p : 0 < m) (s : Finset ℕ)
    (sub : s ⊆ range (16^m))
    (budget : 4*(∑ v ∈ s, charge m v) ≤ 17*m*(s.card:ℤ)) :
    (m:ℤ)*s.card ≤ 70*(16:ℤ)^m := by
  have lo := Finset.sum_le_sum (s:=s)
    (f:=fun v => 2*(m:ℤ)*(9*m-2*charge m v)*2-(m:ℤ)^2)
    (g:=fun v => 4*gap m v^2)
    (by
      intro i _
      unfold gap
      rw [show 4*(9*(m:ℤ)-2*charge m i)^2 =
        2*(m:ℤ)*(9*m-2*charge m i)*2-(m:ℤ)^2 + (2*(9*m-2*charge m i)-m)^2 by ring]
      exact le_add_of_nonneg_right (sq_nonneg _))
  rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_sub_distrib,← mul_sum _ _ 2,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum _ _ 4] at lo
  have up : (∑ i ∈ s, gap m i^2) ≤ ∑ i ∈ range (16^m), gap m i^2 :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have mp : (0:ℤ) < m := by omega
  apply le_of_mul_le_mul_left _ mp
  calc
    _ ≤ 2*(m:ℤ)*((s.card:ℤ)*(9*m)-2*∑ i ∈ s, charge m i)*2 - (s.card:ℤ)*(m:ℤ)^2 := by
      have b := mul_le_mul_of_nonneg_left budget mp.le
      have z := sub_nonneg.mpr b
      rw [show 2*(m:ℤ)*((s.card:ℤ)*(9*m)-2*∑ i ∈ s, charge m i)*2 - (s.card:ℤ)*(m:ℤ)^2 =
        m*((m:ℤ)*s.card) + 2*(m*(17*(m:ℤ)*s.card)-m*(4*∑ i ∈ s, charge m i)) by ring]
      exact le_add_of_nonneg_right (by omega)
    _ ≤ 4*∑ i ∈ s, gap m i^2 := lo
    _ ≤ 4*∑ i ∈ range (16^m), gap m i^2 := by omega
    _ = _ := by rw [show (4:ℤ)=2*2 by decide, mul_assoc,energy];ring

#print axioms sparse
end SpiralEnergy
