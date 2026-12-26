import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FinCases

lemma six_input_certificate (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (x y : Fin 6 → ℕ) (hx : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i, (a * x i + 1) * ((b * x i + 1) * (c * x i + 1)) = y i * y i) :
    ∃ u : Fin 3 → ℕ, Function.Injective u ∧ (∀ i, 0 < u i) ∧
      6 ≤ {t : ℕ | 0 < t ∧ IsSquare (∏ j, (u j * t + 1))}.encard := by
  refine ⟨![a, b, c], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · have hcard : (↑(Finset.univ.image x) : Set ℕ).encard = 6 := by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hx]
      simp
    rw [← hcard]
    apply Set.encard_le_encard
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hp i, y i, by simpa [Fin.prod_univ_succ] using hs i⟩
#print axioms six_input_certificate
