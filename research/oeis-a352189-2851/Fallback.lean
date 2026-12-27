import Block

namespace OMA.S_oeis_a352189

theorem fallback {a : ℕ → ℕ} {r k i : ℕ} (g : Greedy a) (hr : 1 < r) (hk : 0 < k)
    (hx : r ∣ a (i+1)) (large : r*k < a (i+2))
    (conflict : ¬ (a (i+2)).Coprime (a i)) :
    ∃ j < i+2, a j = r*k := by
  by_contra h
  exact conflict (block g hr hk hx large fun j hj e => h ⟨j,hj,e⟩).2

#print axioms fallback
end OMA.S_oeis_a352189
