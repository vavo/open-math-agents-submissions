import Chains
open Finset
namespace OMA.S_oeis_a402170
variable {S : ℕ → ℕ → ℕ} {n i w L : ℕ} {E : Finset ℕ} {x : ℕ → ℕ → ℕ}

lemma layer (a : IsSumArray S) (hi : 0 < i) (start : ∀ k ∈ E, x 0 k = k)
    (edge : ∀ r < L, ∀ k ∈ E, arc S n w i (x (r+1) k) (x r k)) :
    ∀ r ≤ L, Set.InjOn (x r) E := by
  intro r
  induction r with
  | zero =>
    intro _ k hk j hj e
    rwa [start k hk, start j hj] at e
  | succ r ih =>
    intro h k hk j hj e
    have u := (edge r h k hk).2.2
    have v := (edge r h j hj).2.2
    rw [e] at u
    exact ih (by omega) hk hj (row_inj a hi (by omega))

lemma windows (a : IsSumArray S) (hi : 0 < i) (hn : 0 < n)
    (start : ∀ k ∈ E, x 0 k = k)
    (edge : ∀ r < L, ∀ k ∈ E, arc S n w i (x (r+1) k) (x r k)) :
    L * (E.card * (E.card+1)) + 2 * ∑ k ∈ E, S i k ≤
      2 * ∑ k ∈ E, S i (x L k) := by
  have step (r : ℕ) (h : r < L) :
      E.card * (E.card+1) + 2 * ∑ k ∈ E, S i (x r k) ≤
        2 * ∑ k ∈ E, S i (x (r+1) k) := by
    let d (k : ℕ) := S n (x (r+1) k) - w
    have pos (k : ℕ) (hk : k ∈ E) := (edge r h k hk).2.1
    have inj : Set.InjOn d E := by
      intro k hk j hj e
      apply layer a hi start edge (r+1) h hk hj
      apply row_inj a hn
      have := pos k hk
      have := pos j hj
      unfold d at e
      omega
    have c := positive_cost (E.image d) (by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      exact Nat.sub_pos_of_lt (pos k hk))
    rw [card_image_of_injOn inj, sum_image inj] at c
    have s : ∑ k ∈ E, S i (x (r+1) k) = ∑ k ∈ E, (d k + S i (x r k)) := by
      apply sum_congr rfl
      intro k hk
      have := pos k hk
      have := (edge r h k hk).2.2
      unfold d
      omega
    rw [s, sum_add_distrib]
    omega
  suffices ∀ t ≤ L, t * (E.card * (E.card+1)) + 2 * ∑ k ∈ E, S i k ≤
      2 * ∑ k ∈ E, S i (x t k) from this L le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    simp [sum_congr (s₁ := E) rfl (fun k hk => congrArg (S i) (start k hk))]
  | succ t ih =>
    intro h
    have := step t h
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

#print axioms windows
end OMA.S_oeis_a402170
