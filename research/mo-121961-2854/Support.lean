import Mathlib.Algebra.BigOperators.Ring.Finset
import Checksum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Cover
open Finset
variable {α : Type} [AddCommGroup α] [DecidableEq α]

def useful (r : α) (B : Finset α) :=
  B.filter (fun x => r ≠ total B ∧ x + (r - total B) ∈ B)

def shadow (r : α) (B : Finset α) := (useful r B).image (fun x => B.erase x)

theorem extra (B A : Finset α) (r : α)
    (sub : A ⊆ B) (size : B.card = A.card+1) (no : ¬ reached A r) :
    A ∈ shadow r B := by
  obtain ⟨x,hx,hB⟩ := exists_eq_insert_iff.mpr ⟨sub,size.symm⟩
  have hxB : x ∈ B := by rw [← hB]; simp
  have erase : B.erase x = A := by rw [← hB, erase_insert hx]
  rw [← erase, miss B r x hxB] at no
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hxB,no⟩,erase⟩

theorem bound (C U : Finset (Finset α)) (r : α)
    (uncov : ∀ A ∈ U, ¬ reached A r)
    (cov : ∀ A ∈ U, ∃ B ∈ C, A ⊆ B ∧ B.card = A.card+1) :
    U.card ≤ ∑ B ∈ C, (useful r B).card := by
  have sub : U ⊆ C.biUnion (shadow r) := by
    intro A h
    obtain ⟨B,hB,s,c⟩ := cov A h
    exact mem_biUnion.mpr ⟨B,hB,extra B A r s c (uncov A h)⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun B _ => card_image_le))

theorem mass (C U E : Finset (Finset α)) (r : α) (k t : ℕ)
    (uncov : ∀ A ∈ U, ¬ reached A r)
    (cov : ∀ A ∈ U, ∃ B ∈ C, A ⊆ B ∧ B.card = A.card+1)
    (size : ∀ B ∈ C, B.card = k)
    (typ : ∀ B ∈ C, B ∉ E → (useful r B).card ≤ t) :
    U.card ≤ (C.filter (fun B => r ≠ total B)).card * t + E.card * k := by
  apply (bound C U r uncov cov).trans
  calc
    _ ≤ ∑ B ∈ C, ((if r ≠ total B then t else 0) + (if B ∈ E then k else 0)) := by
      apply sum_le_sum
      intro B hB
      by_cases h : B ∈ E
      · have b := (card_le_card (filter_subset (fun x => r ≠ total B ∧ x + (r - total B) ∈ B) B)).trans_eq (size B hB)
        exact b.trans (by simp [h])
      by_cases h' : r ≠ total B
      · simpa [h,h'] using typ B hB h
      · simp [useful, h, h']
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right k (card_le_card
        (show C.filter (fun B => B ∈ E) ⊆ E from fun _ hb => (mem_filter.mp hb).2))) _

#print axioms mass
end Cover
