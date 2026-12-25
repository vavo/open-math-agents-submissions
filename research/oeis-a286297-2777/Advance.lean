import Chain
namespace OMA.GreedyQueens
open Finset

/-- A skipped positive column d with no smaller x-label contributes a
vertex whose column is still unfilled at the proposed vertical successor. -/
theorem capable {k : ℕ} {y p d : ℤ} (m : atY k y p) (hd : 0 < d) (hp : d < p)
    (free : ∀ v, atY k v d → y+2*p ≤ v+2*d) :
    pending k y d ∧ ∀ v, atY k v d → y+2*(p-d) < v := by
  have strict : ∀ v, atY k v d → y+2*(p-d) < v := by
    intro v n
    have := free v n
    by_contra! h
    have := unique n m (by omega)
    omega
  exact ⟨⟨hd,⟨p,hp,m⟩,fun v n => by have := strict v n; omega⟩,strict⟩

/-- Each positive advance is at most the number of possible vertical
departures at this label. Earlier columns need only be covered by seen. -/
theorem advance {k : ℕ} {y : ℤ} {p i : ℕ} (m : atY k y p)
    (seen : Finset ℕ) (size : seen.card < i)
    (prev : ∀ d : ℕ, 0 < d → ∀ v, atY k v d → v+2*d < y+2*p → d ∈ seen) :
    ∃ S : Finset ℕ, p-i ≤ S.card ∧ ∀ d ∈ S, pending k y d ∧
      ∀ v, atY k v d → y+2*((p : ℤ)-d) < v := by
  refine ⟨(Ico 1 p) \ seen,?_,?_⟩
  · have : (Ico 1 p).card ≤ ((Ico 1 p) \ seen).card + seen.card := card_le_card_sdiff_add_card
    rw [Nat.card_Ico] at this
    omega
  intro d hd
  obtain ⟨h,miss⟩ := mem_sdiff.mp hd
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  apply capable m (by omega) (by omega)
  intro v n
  exact le_of_not_gt fun b => miss (prev d lo v n b)

#print axioms advance
end OMA.GreedyQueens
