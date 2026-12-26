import Counting
namespace Ports
open Finset

theorem cross (t : Fin 9 → ℕ) (s : ∑ i, t i = 12) :
    ∑ i, t i * (4 - t i) ≤ 30 := by
  calc
    _ ≤ ∑ i, (2 + t i) := by
      apply sum_le_sum
      intro i _
      by_cases h : 4 ≤ t i
      · simp [Nat.sub_eq_zero_of_le h]
      have : t i = 0 ∨ t i = 1 ∨ t i = 2 ∨ t i = 3 := by omega
      rcases this with h|h|h|h <;> simp [h]
    _ = 30 := by simp [sum_add_distrib,s]

theorem three (e : Fin 9 → ℕ) (lo : ∀ i, 8 ≤ e i)
    (hi : ∑ i, e i ≤ 78) :
    3 ≤ (univ.filter fun i => e i = 8).card := by
  have h : ∑ _i : Fin 9, 9 ≤ ∑ i, (e i + if e i = 8 then 1 else 0) := by
    apply sum_le_sum
    intro i _
    specialize lo i
    split <;> omega
  rw [sum_add_distrib, ← sum_filter] at h
  simp at h
  omega

theorem choices (e : Fin 9 → ℕ) (lo : ∀ i, 8 ≤ e i) (t : Fin 9 → ℕ)
    (s : ∑ i, t i = 12) (hi : ∑ i, e i ≤ 48 + ∑ i, t i * (4 - t i))
    (port : Fin 9 → Fin 4 → Finset (Fin 4))
    (size : ∀ i j, (port i j).card ≤ 2)
    (miss : ∀ i, e i = 8 → ∀ a, ∃ j, a ∉ port i j)
    (cover : ∀ i, e i = 8 → ∀ a, ∃ j, a ∈ port i j) :
    ∃ g : Finset (Fin 9), 3 ≤ g.card ∧
      ∀ i ∈ g, ∃ j k, Disjoint (port i j) (port i k) := by
  refine ⟨univ.filter fun i => e i = 8, three e lo (by have := cross t s; omega), ?_⟩
  intro i hi
  have h := (mem_filter.mp hi).2
  apply separate (port i) (size i) (miss i h)
  intro a b c
  have p : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    revert a b c
    decide
  obtain ⟨d,hd⟩ := p
  obtain ⟨j,hj⟩ := cover i h d
  exact ⟨j,d,hj,hd⟩
#print axioms choices
end Ports
