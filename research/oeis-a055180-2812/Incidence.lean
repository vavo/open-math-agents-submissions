import Crowd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
open Finset
namespace OMA.S_oeis_a055180

/-- Rows in A are old producers. B indexes records emitted during the interval.
An entry of G is an old producer that reported the given record.
R counts reports into the first d+1 labels. -/
theorem singleton_bound (d L : ℕ) (A B : Finset ℕ) (G : ℕ → ℕ → Prop)
    [DecidableRel G] (R : ℕ → ℕ)
    (ha : A.card = d) (hb : B.card = L)
    (old : ∀ i ∈ A, R i ≤ d+1)
    (miss : ∀ i ∈ A, (B.filter fun j => ¬ G i j).card ≤ d)
    (young : ∀ j ∈ B, R j ≤ d+1)
    (fast : ∀ j ∈ B, (∀ i ∈ A, G i j) → R j ≤ d)
    (need : (d+1)*L ≤ (∑ i ∈ A, R i) + (∑ j ∈ B, R j) + (d+1)*(4*d+5)) :
    L ≤ 6*d^2+10*d+5 := by
  have a : ∑ i ∈ A, R i ≤ d*(d+1) := by
    simpa [ha] using sum_le_sum old
  have p (j : ℕ) (hj : j ∈ B) : R j ≤ d + ∑ i ∈ A, if G i j then 0 else 1 := by
    by_cases h : ∀ i ∈ A, G i j
    · exact le_trans (fast j hj h) (Nat.le_add_right ..)
    · push Not at h
      obtain ⟨i,hi,hg⟩ := h
      have q := single_le_sum (f := fun i => if G i j then 0 else (1 : ℕ))
          (fun _ _ => Nat.zero_le _) hi
      simp [hg] at q
      exact le_trans (young j hj) (Nat.add_le_add_left q _)
  have b := sum_le_sum p
  rw [sum_add_distrib, sum_comm, sum_const, hb] at b
  simp at b
  have q (i : ℕ) (hi : i ∈ A) : (∑ j ∈ B, if G i j then 0 else 1 : ℕ) ≤ d := by
    simpa [card_filter, ite_not] using miss i hi
  have c : (∑ i ∈ A, ∑ j ∈ B, if G i j then 0 else 1 : ℕ) ≤ d*d := by
    simpa [ha] using sum_le_sum q
  nlinarith
end OMA.S_oeis_a055180
#print axioms OMA.S_oeis_a055180.singleton_bound
