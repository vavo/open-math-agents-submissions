import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Ports
variable {ι α : Type}

/-- An intersecting family of pairs covering four labels must have a common label. -/
theorem separate [Nonempty ι] (s : ι → Finset α)
    (small : ∀ i, (s i).card ≤ 2)
    (missing : ∀ a, ∃ i, a ∉ s i)
    (four : ∀ a b c : α, ∃ i, ∃ d ∈ s i, d ≠ a ∧ d ≠ b ∧ d ≠ c) :
    ∃ i j, Disjoint (s i) (s j) := by
  classical
  by_contra! bad
  have hit (i j : ι) := not_disjoint_iff.mp (bad i j)
  have two (i : ι) {a b : α} (ha : a ∈ s i) (hb : b ∈ s i) (hab : a ≠ b)
      {c : α} (hc : c ∈ s i) : c = a ∨ c = b := by
    by_contra! h
    have sub : ({c, a, b} : Finset α) ⊆ s i := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have bound := (card_le_card sub).trans (small i)
    simp [h.1,h.2,hab] at bound
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a,ai,_⟩ := hit i i
  obtain ⟨j,aj⟩ := missing a
  obtain ⟨b,bi,bj⟩ := hit i j
  have ab : a ≠ b := by rintro rfl; exact aj bj
  obtain ⟨k,bk⟩ := missing b
  obtain ⟨c,cj,ck⟩ := hit j k
  obtain ⟨u,ui,uk⟩ := hit i k
  have ak : a ∈ s k := by
    rcases two i ai bi ab ui with rfl|rfl
    · exact uk
    · exact (bk uk).elim
  obtain ⟨l,d,dl,da,db,dc⟩ := four a b c
  obtain ⟨x,xi,xl⟩ := hit i l
  rcases two i ai bi ab xi with rfl | rfl
  · obtain ⟨y,yj,yl⟩ := hit j l
    rcases two l dl xl da yl with rfl|rfl
    · exact (two j bj cj (by rintro rfl; exact bk ck) yj).elim db dc
    · exact aj yj
  · obtain ⟨y,yk,yl⟩ := hit k l
    rcases two l dl xl db yl with rfl|rfl
    · exact (two k ak ck (by rintro rfl; exact aj cj) yk).elim da dc
    · exact bk yk

#print axioms separate
end Ports
