import OMAReductions.R_oeis_a336744_R2_H2_R1

-- Credit: @vavo

private lemma pair (r t h : ℤ) (hr : 0 ≤ r) (ht : 1 ≤ t) (hh : 0 ≤ h)
    (he : (2*r+1)*h + 3*r = 5*r^2 + 1 + 5*t^2) :
    ∃ x y u v : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ v ∧
      x < 2*h ∧ y < 2*h ∧ u < 2*h ∧ v < 2*h ∧ 1 ≤ x ∧
      x^2+y^2 = u*(2*h)+v ∧ u^2+v^2 = x*(2*h)+y := by
  have a : r + 2*t ≤ h := by
    by_contra! ha
    have hb : h+1 ≤ r+2*t := by omega
    nlinarith only [he, mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r+1 by omega),
      sq_nonneg (r-t), sq_nonneg (r-1), sq_nonneg (t-1), sq_nonneg t]
  have b : 2*r+t ≤ h+1 := by
    by_contra! ha
    have hb : h+2 ≤ 2*r+t := by omega
    nlinarith only [he, mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r+1 by omega),
      sq_nonneg (2*r-2*t-1), sq_nonneg (4*t-1), sq_nonneg t]
  have c : 2*t < h+r := by
    by_cases h0 : r = 0
    · subst r
      nlinarith
    · omega
  refine ⟨h+1-2*r+t, h-r-2*t, h+1-2*r-t, h-r+2*t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | omega | nlinarith only [he]

theorem OMA.solution : OMA.R_oeis_a336744_R2_H2_R1.H1 := by
  intro r t h ht he
  obtain ⟨x,y,u,v,hx,hy,hu,hv,eq⟩ := pair r t h (by omega) (by omega) (by omega) (by exact_mod_cast he)
  refine ⟨x.toNat,y.toNat,u.toNat,v.toNat,?_⟩
  rw [← Int.toNat_of_nonneg hx, ← Int.toNat_of_nonneg hy, ← Int.toNat_of_nonneg hu,
    ← Int.toNat_of_nonneg hv] at eq
  exact_mod_cast eq
