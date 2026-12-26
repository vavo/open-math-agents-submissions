import Starts
namespace OMA.S_oeis_a399903

/-- A pair left to later rows while a helper search passes its first point
must be separated from the current cut sum by an already consumed jump. -/
theorem bypass {a : ℕ → ℕ → ℕ}
    {r i u k x : ℕ} (ir : i < r) (pos : 0 < k)
    (e : IsLeast {v | Helper a i u k v} (a i u))
    (lo : sumPrefix a i u + k < x) (hi : x < sumPrefix a i (u+1))
    (p : Available a r x) (q : Available a r (x+k)) :
    ∃ j < u, sumPrefix a i u + a i j = x := by
  by_contra! bad
  let z := x - sumPrefix a i u
  have f : Helper a i u k z := by
    have g : sumPrefix a i u + z = x := by unfold z; omega
    refine ⟨⟨by omega,fun j hj eq => ?_⟩,by omega,?_⟩
    · exact bad j hj (by omega)
    · rw [g]
      exact ⟨fun t ht => p t (lt_trans ht ir),fun t ht => q t (lt_trans ht ir)⟩
  have small : a i u ≤ z := e.2 f
  rw [add] at hi
  unfold z at small
  omega

theorem second {a : ℕ → ℕ → ℕ}
    {r i x : ℕ} (ir : i < r) (one : a i 1 = 1)
    (e : IsLeast {v | Helper a i 2 2 v} (a i 2))
    (lo : a i 0 + 3 < x) (hi : x < sumPrefix a i 3)
    (p : Available a r x) (q : Available a r (x+2)) :
    2 * a i 0 + 1 = x := by
  have b : sumPrefix a i 2 = a i 0 + 1 := by
    rw [add,one]
    simp [sumPrefix]
  obtain ⟨j,hj,eq⟩ := bypass ir (by decide) e (by omega) hi p q
  rcases show j = 0 ∨ j = 1 by omega with hj|hj
  · rw [hj,b] at eq
    omega
  · rw [hj,b,one] at eq
    omega

#print axioms second
end OMA.S_oeis_a399903
