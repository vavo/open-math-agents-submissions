import Arcs
open Finset
namespace OMA.S_oeis_a402170

/-- b may move up with the column, e.g. a linear deadline. -/
theorem chain_cost {S : ℕ → ℕ → ℕ} {n w i : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}
    (a : IsSumArray S) (hn : 0 < n) (hi : 0 < i)
    (e : ∀ k ∈ E, arc S n w i (f k) k)
    (b : ℕ → ℕ) (mb : Monotone b) (be : ∀ k ∈ E, b k ≤ S i k) :
    let A := E.image f
    let H := fun k => S i k - b k
    E.card * (E.card + 1) +
      2 * ((∑ k ∈ E, (b k - b (f k))) + ∑ k ∈ E \ A, H k) ≤
        2 * ∑ k ∈ A \ E, H k := by
  intro A H
  let d := fun k => S n (f k) - w
  have hf := donor_inj a hi e
  have hd : Set.InjOn d E := by
    intro x hx y hy eq
    apply hf hx hy
    apply row_inj a hn
    have := (e x hx).2.1
    have := (e y hy).2.1
    unfold d at eq
    omega
  have cost := positive_cost (E.image d) (by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    exact Nat.sub_pos_of_lt (e k hk).2.1)
  rw [card_image_of_injOn hd, sum_image hd] at cost
  have edge (k : ℕ) (hk : k ∈ E) :
      H (f k) = d k + (b k - b (f k)) + H k := by
    obtain ⟨lt,gt,eq⟩ := e k hk
    have := mb lt.le
    have := be k hk
    unfold H d
    omega
  have g : ∑ k ∈ A, H k = ∑ k ∈ E, (d k + (b k - b (f k)) + H k) := by
    rw [sum_image hf]
    exact sum_congr rfl edge
  rw [sum_add_distrib, sum_add_distrib] at g
  have u := sum_sdiff (f := H) (show A ∩ E ⊆ A from inter_subset_left)
  have v := sum_sdiff (f := H) (show A ∩ E ⊆ E from inter_subset_right)
  rw [sdiff_inter_self_left] at u
  rw [sdiff_inter_self_right] at v
  omega

#print axioms chain_cost
end OMA.S_oeis_a402170
