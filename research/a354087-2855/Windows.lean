import Mathlib.Combinatorics.Additive.CauchyDavenport

open Finset
open scoped Pointwise
namespace Rise

/-- Free digits are divided into windows. Each window contributes the
set of residues of the submasks in that window, including zero. -/
def sums {p : ℕ} : List (Finset (ZMod p)) → Finset (ZMod p)
  | [] => {0}
  | A :: L => A + sums L

theorem reachable {p : ℕ} (hp : p.Prime) (L : List (Finset (ZMod p)))
    (zero : ∀ A ∈ L, 0 ∈ A) :
    0 ∈ sums L ∧ min p (1 + (L.map fun A => A.card - 1).sum) ≤ (sums L).card := by
  induction L with
  | nil => simp [sums]
  | cons A L ih =>
    have z := zero A (by simp)
    obtain ⟨t,b⟩ := ih (fun B h => zero B (by simp [h]))
    have c := ZMod.cauchy_davenport hp (show A.Nonempty from ⟨_,z⟩)
      (show (sums L).Nonempty from ⟨_,t⟩)
    have a := card_pos.mpr (show A.Nonempty from ⟨_,z⟩)
    rw [sums]
    refine ⟨by simpa using add_mem_add z t, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Forbidden one-bit overlaps rule out the negated singleton residues. -/
theorem obstruction {p : ℕ} (hp : p.Prime) (L : List (Finset (ZMod p)))
    (zero : ∀ A ∈ L, 0 ∈ A) (T : Finset (ZMod p)) (t : T.Nonempty)
    (avoid : Disjoint (sums L) T) :
    1 + (L.map fun A => A.card - 1).sum + T.card ≤ p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have lower := (reachable hp L zero).2
  have bound := card_le_univ (sums L ∪ T)
  rw [card_union_of_disjoint avoid, ZMod.card] at bound
  have h := card_pos.mpr t
  omega

#print axioms obstruction
end Rise
