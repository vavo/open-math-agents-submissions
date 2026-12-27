import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Pairwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Cross
open Finset
variable {α : Type} [DecidableEq α] {P Q : Finset (Finset α)} {r s e : ℕ}

def Robust (P : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ D : Finset α, D.card < r → ∃ A ∈ P, Disjoint A D

theorem pack (hp : Robust P r) (B : Finset α)
    (meet : ∀ A ∈ P, (A ∩ B).Nonempty)
    (cap : ∀ A ∈ P, (A ∩ B).card ≤ e)
    (m : ℕ) (hm : ∀ i < m, i * e < r) :
    ∃ U ⊆ P, U.card = m ∧
      Set.Pairwise (U : Set (Finset α)) (fun A C => Disjoint (A ∩ B) (C ∩ B)) := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨U,sub,size,sep⟩ := ih fun i hi => hm i (by omega)
    let D := U.biUnion fun A => A ∩ B
    have small : D.card < r := calc
      _ ≤ ∑ A ∈ U, (A ∩ B).card := card_biUnion_le
      _ ≤ ∑ _A ∈ U, e := sum_le_sum fun A hA => cap A (sub hA)
      _ = m * e := by simp [size]
      _ < _ := hm m (by omega)
    obtain ⟨A,hA,avoid⟩ := hp D small
    have apart : ∀ C ∈ U, Disjoint (A ∩ B) (C ∩ B) := by
      intro C hC
      exact avoid.mono inter_subset_left (subset_biUnion_of_mem (fun C => C ∩ B) hC)
    have fresh : A ∉ U := by
      intro ha
      exact (meet A hA).ne_empty (disjoint_self.mp (apart A ha))
    refine ⟨insert A U, insert_subset hA sub, by rw [card_insert_of_notMem fresh, size], ?_⟩
    rw [coe_insert]
    exact sep.insert fun C hC _ => ⟨apart C hC, (apart C hC).symm⟩

#print axioms pack
end Cross
