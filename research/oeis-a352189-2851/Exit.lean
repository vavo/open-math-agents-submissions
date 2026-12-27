import Block

namespace OMA.S_oeis_a352189

variable {a : ℕ → ℕ} {r s i m : ℕ}

theorem exit_step (g : Greedy a) (hr : r.Prime) (hs : s.Prime)
    (prev : a i = s) (now : a (i+1) = r*s)
    (hm : 0 < m) (dm : r ∣ m) (sm : ¬s ∣ m)
    (missing : ∀ j < i+2, a j ≠ m) :
    r ∣ a (i+2) ∧ ¬ s ∣ a (i+2) ∧ a (i+2) ≤ m := by
  have step := g.2.2 i
  have av : Eligible a i m := by
    refine ⟨hm,missing,lt_of_lt_of_le hr.one_lt ?_⟩
    rw [now]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd dm (dvd_mul_right r s))
  have cm : m.Coprime (a i) := by
    rw [prev]
    exact (hs.coprime_iff_not_dvd.mpr sm).symm
  have cy := step.1.2 ⟨m,av,cm⟩
  rw [prev] at cy
  have sy := hs.coprime_iff_not_dvd.mp cy.symm
  refine ⟨?_,sy,step.2 ⟨av,fun _ => cm⟩⟩
  by_contra h
  have c := ((hr.coprime_iff_not_dvd.mpr h).mul_left cy.symm).symm
  have share := step.1.1.2.2
  rw [now,c.gcd_eq_one] at share
  exact Nat.lt_irrefl _ share

theorem gap_exit (g : Greedy a) (hr : r.Prime) (hs : s.Prime)
    (prev : a i = s) (now : a (i+1) = r*s)
    (hm : 0 < m) (dm : r ∣ m) (sm : ¬s ∣ m)
    (N p : ℕ) (before : i+2 < N) (smaller : r < p) (hp : p.Prime)
    (missing : ∀ j < N, a j ≠ m)
    (seen : ∀ b, 0 < b → b < p → ∃ j < i+2, a j = b) :
    p + r < m := by
  obtain ⟨dy,_,le⟩ := exit_step g hr hs prev now hm dm sm
    fun j hj => missing j (lt_trans hj before)
  have step := (g.2.2 i).1.1
  have py : p < a (i+2) := by
    rcases lt_trichotomy (a (i+2)) p with lt|eq|gt
    · obtain ⟨j,hj,ej⟩ := seen _ step.1 lt
      exact (step.2.1 j hj ej).elim
    · rw [eq] at dy
      exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp dy).not_lt smaller |>.elim
    · exact gt
  have Lt := lt_of_le_of_ne le (missing _ before)
  have dr := Nat.le_of_dvd (Nat.sub_pos_of_lt Lt) (Nat.dvd_sub dm dy)
  omega

#print axioms gap_exit
end OMA.S_oeis_a352189
