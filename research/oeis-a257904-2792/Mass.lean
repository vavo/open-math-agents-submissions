import Core
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Mass
theorem bound (s : Finset ℤ) (hz : 0 ∉ s) (m : ℕ) :
    ∑ z ∈ s, max (m - |z| : ℤ) 0 ≤ (m : ℤ)*(m-1) := by
  induction m with
  | zero =>
    exact (sum_nonpos (fun i _ => by have := abs_nonneg i; omega)).trans (by simp)
  | succ m ih =>
    let lo := s.filter (fun i => |i| ≤ (m : ℤ))
    have hs : insert 0 lo ⊆ Icc (-(m:ℤ)) (m:ℤ) := by
      intro i hi
      rw [mem_Icc]
      rcases mem_insert.mp hi with rfl|hm
      · omega
      · exact abs_le.mp (mem_filter.mp hm).2
    have hc := card_le_card hs
    have hn : (0:ℤ) ∉ lo := fun h => hz (mem_filter.mp h).1
    rw [card_insert_of_notMem hn,Int.card_Icc] at hc
    have hl : (lo.card : ℤ) ≤ 2*m := by omega
    have H : ∀ i : ℤ, max (((m+1:ℕ):ℤ) - |i|) 0 =
        max ((m:ℤ) - |i|) 0 + if |i| ≤ (m:ℤ) then 1 else 0 := by
      intro i; split <;> omega
    simp_rw [H]
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    push_cast
    unfold lo at hl
    nlinarith

theorem cover (s : Finset ℤ) (hz : 0 ∉ s) (m : ℕ) (h : ℤ) (ne : h ≠ 0)
    (good : |h| + (m:ℤ)*(m-1) < (m:ℤ) + ∑ z ∈ s, ((m:ℤ) - |z|)) : h ∈ s := by
  by_contra ht
  have H := bound (insert h s) (by simp [hz, Ne.symm ne]) m
  rw [sum_insert ht] at H
  have hi : ∑ z ∈ s, ((m:ℤ) - |z|) ≤ ∑ z ∈ s, max ((m:ℤ) - |z|) 0 :=
    sum_le_sum (fun _ _ => le_max_left _ _)
  omega
#print axioms cover
end Mass
