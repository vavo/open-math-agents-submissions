import OMAReductions.R_oeis_a254748_R2_H2_R1

-- Credit: @vavo

private def statePair (p M a : ℕ) :=
  (p^a % M, (∑ i ∈ Finset.range (a+1), p^i) % M)

private theorem reach (p M : ℕ) (L : List (ℕ × ℕ))
    (start : statePair p M 1 ∈ L)
    (closed : ∀ v ∈ L, (v.1*p % M,(v.2 + v.1*p) % M) ∈ L)
    (a : ℕ) (ha : 0 < a) : statePair p M a ∈ L := by
  induction a, ha using Nat.le_induction with
  | base => exact start
  | succ a ha ih =>
    have h := closed _ ih
    simp only [statePair, Nat.mod_mul_mod, Nat.mod_add_mod] at h
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod] at h
    unfold statePair
    rw [Finset.sum_range_succ, pow_succ]
    exact h

private theorem exclude (r M : ℕ) (A B C : List (ℕ × ℕ))
    (hA : ∀ a, 0 < a → statePair 3 M a ∈ A)
    (hB : ∀ b, 0 < b → statePair 5 M b ∈ B)
    (hC : ∀ c, 0 < c → statePair r M c ∈ C)
    (check : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
      (x.2*y.2*z.2)%M ≠ (2*(x.1*y.1*z.1))%M)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑ i ∈ Finset.range (a+1), 3^i) * (∑ i ∈ Finset.range (b+1), 5^i) *
    (∑ i ∈ Finset.range (c+1), r^i) ≠ 2 * (3^a * 5^b * r^c) := by
  intro e
  apply check _ (hA a ha) _ (hB b hb) _ (hC c hc)
  simpa only [statePair, Nat.mul_mod, Nat.mod_mod] using congrArg (· % M) e

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H3 := by
  rintro r a b c (rfl|rfl|rfl) ha hb hc
  · exact exclude 7 20 [(3, 4), (9, 13), (7, 0), (1, 1)] [(5, 6), (5, 11), (5, 16), (5, 1)] [(7, 8), (9, 17), (3, 0), (1, 1)]
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide +kernel) a b c ha hb hc
  · exact exclude 11 252 [(3, 4), (9, 13), (27, 40), (81, 121), (243, 112), (225, 85), (171, 4)] [(5, 6), (25, 31), (125, 156), (121, 25), (101, 126), (1, 127), (5, 132), (25, 157), (125, 30), (121, 151), (101, 0), (1, 1)] [(11, 12), (121, 133), (71, 204), (25, 229), (23, 0), (1, 1)]
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide +kernel) a b c ha hb hc
  · exact exclude 13 20 [(3, 4), (9, 13), (7, 0), (1, 1)] [(5, 6), (5, 11), (5, 16), (5, 1)] [(13, 14), (9, 3), (17, 0), (1, 1)]
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (reach _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide +kernel) a b c ha hb hc
