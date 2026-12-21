import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1

-- Adapted from @DiscoCharlie’s proof of the parent step in #192780.
theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1.H2 := by
  intro G hray f g hf hg hdisj hbip
  let h : ℕ → _ := fun n => if n % 2 = 0 then f (n / 2) else g (n / 2)
  have hinj : Function.Injective h := by
    intro a b hab
    dsimp only [h] at hab
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · rw [if_pos ha, if_pos hb] at hab
      have := hf hab
      omega
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd hab (hdisj _ _)
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd hab.symm (hdisj _ _)
    · rw [if_neg ha, if_neg hb] at hab
      have := hg hab
      omega
  have hadj : ∀ n, G.Adj (h n) (h (n + 1)) := by
    intro n
    dsimp only [h]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [if_pos hn, if_neg hn1, hdiv]
      exact hbip (n / 2) (n / 2)
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos hn1]
      exact (hbip ((n + 1) / 2) (n / 2)).symm
  exact hray ⟨h, hinj, hadj⟩
