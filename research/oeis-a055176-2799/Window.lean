import Sync

namespace OMA.S_oeis_a055176

theorem afterTwo {t y L : ℕ} (start : c t y = 2)
    (still : c (t+L) y = L+2) {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ L+2) :
    m ∈ stage (t+(m-2)+1) := by
  have a := grow (show 0 < c t y by omega) (m-2)
  have b := grow (show 0 < c (t+(m-2)) y by omega) (L-(m-2))
  rw [show t+(m-2)+(L-(m-2)) = t+L by omega] at b
  exact occurs (v := y) (by omega) (by omega)

theorem byTwos
    (h : ∀ L, ∃ t y, c t y = 2 ∧ c (t+L) y = L+2) :
    ∀ m, 0 < m → ∃ t, m ∈ stage t := by
  intro m hm
  by_cases e : m = 1
  · subst m; exact ⟨1, by decide⟩
  obtain ⟨t,y,a,b⟩ := h m
  exact ⟨_, afterTwo a b (by omega) (by omega)⟩

#print axioms byTwos
end OMA.S_oeis_a055176
