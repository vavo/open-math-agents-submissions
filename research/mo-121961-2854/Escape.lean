import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Cover
open Finset
variable {ι α : Type} [DecidableEq α]

def options (A F : Finset α) : ℕ := (F \ A).card

theorem choices (S : Finset (Finset α)) (F : Finset α)
    (one : ∀ x ∈ F, S.card ≤ 3 * (S.filter (fun A => x ∉ A)).card) :
    F.card * S.card ≤ 3 * ∑ A ∈ S, options A F := by
  have eq : ∑ x ∈ F, (S.filter (fun A => x ∉ A)).card = ∑ A ∈ S, options A F := by
    have expand : ∀ x : α, (S.filter (fun A => x ∉ A)).card =
        ∑ A ∈ S, if x ∉ A then 1 else 0 := by
      intro x
      rw [sum_boole, Nat.cast_id]
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    rw [sum_boole,Nat.cast_id]
    unfold options
    congr 1
    ext x
    simp
  rw [← eq, mul_sum]
  simpa using sum_le_sum one

theorem fiber (S : Finset (Finset α)) (F : Finset α) (L H : ℕ)
    (one : ∀ x ∈ F, S.card ≤ 3 * (S.filter (fun A => x ∉ A)).card)
    (few : F.card ≤ L → S.card ≤ H * (S.filter (fun A => F ⊆ A)).card) :
    L * S.card ≤ 3 * (∑ A ∈ S, options A F) +
      L * H * (S.filter (fun A => F ⊆ A)).card := by
  by_cases small : F.card ≤ L
  · have b := Nat.mul_le_mul_left L (few small)
    rw [← mul_assoc] at b
    exact b.trans (Nat.le_add_left _ _)
  · have b := Nat.mul_le_mul_right S.card (le_of_not_ge small)
    exact (b.trans (choices S F one)).trans (Nat.le_add_right _ _)

theorem escape (I : Finset ι) (S : ι → Finset (Finset α)) (F : ι → Finset α)
    (L H : ℕ)
    (one : ∀ i ∈ I, ∀ x ∈ F i, (S i).card ≤ 3 * ((S i).filter (fun A => x ∉ A)).card)
    (few : ∀ i ∈ I, (F i).card ≤ L →
      (S i).card ≤ H * ((S i).filter (fun A => F i ⊆ A)).card) :
    L * (∑ i ∈ I, (S i).card) ≤
      3 * (∑ i ∈ I, ∑ A ∈ S i, options A (F i)) +
      L * H * (∑ i ∈ I, ((S i).filter (fun A => F i ⊆ A)).card) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => fiber (S i) (F i) L H (one i hi) (few i hi)

#print axioms escape
end Cover
