import Packing2

namespace Cross
open Finset
variable {α : Type} [DecidableEq α] (h : Finset α → ℕ)

def Hot (A : Finset α) (e J : ℕ) (x : α) : Prop :=
  ∃ S ⊆ A, x ∈ S ∧ (A \ S).card < e ∧ h (S.erase x) + J < h S

theorem telescope {A E : Finset α} {e J : ℕ}
    (sub : E ⊆ A) (sm : E.card ≤ e)
    (cold : ∀ x ∈ E, ¬ Hot h A e J x) :
    h A ≤ h (A \ E) + E.card * J := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E fresh ih =>
    have hx := (insert_subset_iff.mp sub).1
    have he := (insert_subset_iff.mp sub).2
    rw [card_insert_of_notMem fresh] at sm ⊢
    have prev := ih he (by omega) (fun y hy => cold y (mem_insert_of_mem hy))
    have step : h (A \ E) ≤ h ((A \ E).erase x) + J := by
      by_contra! bad
      apply cold x (mem_insert_self _ _)
      refine ⟨A \ E, sdiff_subset, mem_sdiff.mpr ⟨hx,fresh⟩, ?_, bad⟩
      have aux : A \ (A \ E) ⊆ E := by
        intro y hy
        obtain ⟨hA,hn⟩ := mem_sdiff.mp hy
        exact by_contra fun hE => hn (mem_sdiff.mpr ⟨hA,hE⟩)
      exact lt_of_le_of_lt (card_le_card aux) (by omega)
    have eq : A \ insert x E = (A \ E).erase x := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [eq,Nat.succ_mul]
    omega

open Classical in
theorem hot_count {A : Finset α} {r e J : ℕ}
    (loss : ∀ D ⊆ A, D.card ≤ r → ∃ E ⊆ A, Disjoint E D ∧
        E.card ≤ e ∧ h (A \ E) + e * J < h A) :
    r < (A.filter (Hot h A e J)).card := by
  by_contra! small
  obtain ⟨E,sub,avoid,sm,drop⟩ := loss _ (filter_subset _ _) small
  have cold : ∀ x ∈ E, ¬ Hot h A e J x := by
    intro x hx hot
    exact disjoint_left.mp avoid hx (mem_filter.mpr ⟨sub hx,hot⟩)
  have bound := telescope h sub sm cold
  have mul := Nat.mul_le_mul_right J sm
  omega

#print axioms telescope
#print axioms hot_count
end Cross
