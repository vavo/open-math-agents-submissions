import OMAReductions.R_oeis_a194428_R1

-- Step oeis-a194428.R1.H2: hypothesis H2 of reduction oeis-a194428.R1
-- Credit: @vavo
-- H2 := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n

theorem OMA.solution : OMA.R_oeis_a194428_R1.H2 := by
  intro n lo hi
  interval_cases n
  · exact ⟨0, 5, by decide, by decide +kernel⟩
  · exact ⟨0, 5, by decide, by decide +kernel⟩
  · exact ⟨0, 5, by decide, by decide +kernel⟩
  · exact ⟨2, 7, by decide, by decide +kernel⟩
  · exact ⟨1, 17, by decide, by decide +kernel⟩
  · exact ⟨0, 5, by decide, by decide +kernel⟩
  · exact ⟨0, 16, by decide, by decide +kernel⟩
  · exact ⟨6, 22, by decide, by decide +kernel⟩
  · exact ⟨0, 5, by decide, by decide +kernel⟩
