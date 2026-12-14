import OMAReductions.R_oeis_a300362_R1

open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

-- The last two entries certify the two square conditions.
private lemma rep (n x y z w r s : ℕ)
    (h : x^2 + y^2 + z^2 + w^2 = n^2 ∧ x + 2*y = r*r ∧ z + 2*w = 3*(s*s) ∧ w % 2 = 0) :
    P n x y z w := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₁, ⟨r, h₂⟩, ⟨s*s, h₃⟩, ⟨s, by rw [h₃, Nat.mul_div_cancel_left _ (by decide)]⟩,
    Nat.even_iff.mpr h₄⟩

theorem OMA.solution : OMA.R_oeis_a300362_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    fin_cases hn
    · exact (Set.ncard_pos (finite_reps 0)).mpr
        ⟨(0, 0, 0, 0), rep 0 0 0 0 0 0 0 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 7)).mpr
        ⟨(1, 4, 4, 4), rep 7 1 4 4 4 3 2 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 9)).mpr
        ⟨(9, 0, 0, 0), rep 9 9 0 0 0 3 0 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 14)).mpr
        ⟨(4, 6, 12, 0), rep 14 4 6 12 0 4 2 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 19)).mpr
        ⟨(2, 17, 8, 2), rep 19 2 17 8 2 6 2 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 22)).mpr
        ⟨(4, 0, 12, 18), rep 22 4 0 12 18 2 4 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 26)).mpr
        ⟨(8, 4, 20, 14), rep 26 8 4 20 14 4 4 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 34)).mpr
        ⟨(4, 16, 28, 10), rep 34 4 16 28 10 6 4 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 41)).mpr
        ⟨(38, 13, 8, 2), rep 41 38 13 8 2 8 2 (by decide)⟩
  · intro n hn
    fin_cases hn
    · exact (Set.ncard_pos (finite_reps 1)).mpr
        ⟨(1, 0, 0, 0), rep 1 1 0 0 0 1 0 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 2)).mpr
        ⟨(0, 2, 0, 0), rep 2 0 2 0 0 2 0 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 3)).mpr
        ⟨(0, 0, 3, 0), rep 3 0 0 3 0 0 1 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 5)).mpr
        ⟨(4, 0, 3, 0), rep 5 4 0 3 0 2 1 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 10)).mpr
        ⟨(0, 8, 0, 6), rep 10 0 8 0 6 4 2 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 11)).mpr
        ⟨(2, 7, 8, 2), rep 11 2 7 8 2 4 2 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 13)).mpr
        ⟨(4, 0, 3, 12), rep 13 4 0 3 12 2 3 (by decide)⟩
    · exact (Set.ncard_pos (finite_reps 15)).mpr
        ⟨(9, 0, 12, 0), rep 15 9 0 12 0 3 2 (by decide)⟩
  · intro n hn
    fin_cases hn
    · exact (Set.one_lt_ncard (finite_reps 28)).mpr
        ⟨(0, 8, 24, 12), rep 28 0 8 24 12 4 4 (by decide),
         (4, 16, 16, 16), rep 28 4 16 16 16 6 4 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 36)).mpr
        ⟨(36, 0, 0, 0), rep 36 36 0 0 0 6 0 (by decide),
         (16, 24, 8, 20), rep 36 16 24 8 20 8 4 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 56)).mpr
        ⟨(28, 4, 20, 44), rep 56 28 4 20 44 6 6 (by decide),
         (16, 24, 48, 0), rep 56 16 24 48 0 8 4 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 76)).mpr
        ⟨(32, 56, 40, 4), rep 76 32 56 40 4 12 4 (by decide),
         (8, 68, 32, 8), rep 76 8 68 32 8 12 4 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 88)).mpr
        ⟨(16, 0, 48, 72), rep 88 16 0 48 72 4 8 (by decide),
         (44, 28, 68, 20), rep 88 44 28 68 20 10 6 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 104)).mpr
        ⟨(28, 4, 100, 4), rep 104 28 4 100 4 6 6 (by decide),
         (92, 4, 20, 44), rep 104 92 4 20 44 10 6 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 136)).mpr
        ⟨(92, 4, 100, 4), rep 136 92 4 100 4 10 6 (by decide),
         (16, 64, 112, 40), rep 136 16 64 112 40 12 8 (by decide), by decide⟩
    · exact (Set.one_lt_ncard (finite_reps 164)).mpr
        ⟨(128, 8, 88, 52), rep 164 128 8 88 52 12 8 (by decide),
         (152, 52, 32, 8), rep 164 152 52 32 8 16 4 (by decide), by decide⟩
