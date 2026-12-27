import Block
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace OMA.S_oeis_a352189

variable {a : ℕ → ℕ} {r i m : ℕ}

/-- Only r can be used on the outgoing edge. -/
theorem single (g : Greedy a) (hr : r.Prime)
    (ent : r ∣ a (i+1)) (only : a (i+1) ∣ r*a i)
    (hm : 0 < m) (dm : r ∣ m) (clean : m.Coprime (a i))
    (missing : ∀ j < i+2, a j ≠ m) :
    r ∣ a (i+2) ∧ a (i+2) ≤ m := by
  have step := g.2.2 i
  have av : Eligible a i m := ⟨hm,missing,lt_of_lt_of_le hr.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd dm ent))⟩
  have cy := step.1.2 ⟨m,av,clean⟩
  refine ⟨?_, step.2 ⟨av,fun _ => clean⟩⟩
  by_contra h
  have c := ((hr.coprime_iff_not_dvd.mpr h).mul_left cy.symm).of_dvd_left only
  exact (Nat.ne_of_gt step.1.1.2.2) c.symm.gcd_eq_one

theorem capacity (g : Greedy a) (hr : r.Prime) (hm : 0 < m) (dm : r ∣ m)
    (N b : ℕ) (L : Finset ℕ) (missing : ∀ j < N, a j ≠ m)
    (edges : ∀ i ∈ L, i+2 < N ∧ r ∣ a (i+1) ∧ a (i+1) ∣ r*a i ∧ m.Coprime (a i))
    (seen : ∀ i ∈ L, ∀ v, 0 < v → v ≤ b → r ∣ v → ∃ j < i+2, a j = v) :
    L.card ≤ ((Finset.Ioo b m).filter fun v => r ∣ v).card := by
  apply Finset.card_le_card_of_injOn (fun i => a (i+2))
  · intro i hi
    obtain ⟨t,ent,only,clean⟩ := edges i hi
    obtain ⟨dy,le⟩ := single g hr ent only hm dm clean fun j hj => missing j (lt_trans hj t)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_,lt_of_le_of_ne le (missing _ t)⟩,dy⟩
    apply lt_of_not_ge
    intro small
    have step := (g.2.2 i).1.1
    obtain ⟨j,hj,ej⟩ := seen i hi _ step.1 small dy
    exact step.2.1 j hj ej
  · intro i _ j _ eq
    change a (i+2) = a (j+2) at eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact ((g.2.2 j).1.1.2.1 _ (Nat.add_lt_add_right lt 2) eq).elim
    · exact e
    · exact ((g.2.2 i).1.1.2.1 _ (Nat.add_lt_add_right gt 2) eq.symm).elim

#print axioms capacity
end OMA.S_oeis_a352189
