import Block

namespace OMA.S_oeis_a352189
variable {a : ℕ → ℕ} {i q t u m : ℕ}

theorem earlier (g : Greedy a) (hq : 1 < q) (ht : t.Prime) (tu : t < u)
    (hx : q ∣ a (i+1)) (hy : a (i+2) = q*u) :
    ∃ j < i+2, t ∣ a j := by
  by_contra h
  have no : ∀ j < i+2, a j ≠ q*t := by
    intro j hj e
    exact h ⟨j,hj,e.symm ▸ dvd_mul_left t q⟩
  have lt : q*t < a (i+2) := by
    rw [hy]
    exact Nat.mul_lt_mul_of_pos_left tu (by omega)
  obtain ⟨n,c⟩ := block g hq ht.pos hx lt no
  rw [hy] at c
  exact n ((c.of_dvd_left (dvd_mul_right q u)).mul_left
    (ht.coprime_iff_not_dvd.mpr fun d => h ⟨i,by omega,d⟩))

theorem outlet (g : Greedy a) (hq : 1 < q) (ht : t.Prime) (tu : t < u)
    (hx : q ∣ a (i+1)) (hy : a (i+2) = q*u) (hm : 0 < m)
    (shares : 1 < m.gcd (q*u)) (clean : m.Coprime (a (i+1)))
    (missing : ∀ j < i+4, a j ≠ m)
    (first : ∀ j < i+2, t ∣ a j → ∀ v, 0 < v → v ≤ u → ∃ l < i+3, a l = v) :
    ∃ y, u < y ∧ y < m ∧ y.Coprime q ∧ ¬ y.Coprime u := by
  obtain ⟨j,hj,d⟩ := earlier g hq ht tu hx hy
  have av : Eligible a (i+1) m :=
    ⟨hm,fun l hl => missing l (by omega), by rw [show i+1+1 = i+2 by omega,hy]; exact shares⟩
  have step := g.2.2 (i+1)
  have cy := (step.1.2 ⟨m,av,clean⟩).of_dvd_right hx
  have le : a (i+3) ≤ m := step.2 ⟨av,fun _ => clean⟩
  refine ⟨a (i+3),?_,lt_of_le_of_ne le (missing _ (by omega)),cy,?_⟩
  · apply lt_of_not_ge
    intro h
    obtain ⟨l,hl,e⟩ := first j hj d _ step.1.1.1 h
    exact step.1.1.2.1 l hl e
  · intro c
    have bad : 1 < (a (i+3)).gcd (a (i+2)) := step.1.1.2.2
    rw [hy,(cy.mul_right c).gcd_eq_one] at bad
    exact Nat.lt_irrefl _ bad

theorem narrow {y : ℕ} (lo : u < y) (hi : y < u+3)
    (odd : y.Coprime 2) : y.Coprime u := by
  have sub : y.Coprime (y-u) := by
    rcases (show y-u = 1 ∨ y-u = 2 by omega) with e|e
    · rw [e]; exact Nat.coprime_one_right _
    · rwa [e]
  exact (Nat.coprime_self_sub_right lo.le).mp sub

#print axioms outlet
#print axioms narrow
end OMA.S_oeis_a352189
