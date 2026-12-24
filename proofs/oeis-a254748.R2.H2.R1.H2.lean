import OMAReductions.R_oeis_a254748_R2_H2_R1

-- Credit: @vavo

private theorem boundSum (p d a : ℕ) (h : d < p) :
    d * (∑ i ∈ Finset.range (a+1), p^i) < (d+1)*p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have le := Nat.mul_le_mul_left (p^a) (show d+1 ≤ p from h)
    nlinarith

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H2 := by
  intro p q r a b c hp hq hr lo pq qr eq
  have test (i j k : ℕ) (hi : i < p) (hj : j < q) (hk : k < r) :
      2*(i*j*k) < (i+1)*(j+1)*(k+1) := by
    have e := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (boundSum p i a hi) (boundSum q j b hj))
      (boundSum r k c hk)
    apply Nat.lt_of_mul_lt_mul_right (a := p^a*q^b*r^c)
    calc
      _ = i*j*k * (2 * (p^a*q^b*r^c)) := by ring
      _ = (i * (∑ t ∈ Finset.range (a+1), p^t)) *
        (j * (∑ t ∈ Finset.range (b+1), q^t)) * (k * (∑ t ∈ Finset.range (c+1), r^t)) := by rw [← eq]; ring
      _ < _ := e
      _ = _ := by ring
  have np : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have p3 : p = 3 := by
    by_contra e
    exact (by decide : ¬ 2*(4*4*4:ℕ) < 5*5*5) (test 4 4 4 (by omega) (by omega) (by omega))
  have oq := hq.odd_of_ne_two (by omega)
  have orr := hr.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := oq
  obtain ⟨v,hv⟩ := orr
  have q5 : q = 5 := by
    by_contra e
    exact (by decide : ¬ 2*(2*6*8:ℕ) < 3*7*9) (test 2 6 8 (by omega) (by omega) (by omega))
  have top : r < 17 := by
    by_contra e
    exact (by decide : ¬ 2*(2*4*16:ℕ) < 3*5*17) (test 2 4 16 (by omega) (by omega) (by omega))
  have n9 : r ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hr
  have n15 : r ≠ 15 := by rintro rfl; exact (by decide : ¬ Nat.Prime 15) hr
  exact ⟨p3,q5,by omega⟩
