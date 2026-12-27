import Frontier
namespace Rise

theorem boundary (u : ℕ → ℕ)
    (valid : ∀ i, 1 < u i ∧ u i % 2 = 1 ∧ Beats (u i) (u (i+1)) ∧
      1 < (u (i+1)).gcd (u i))
    (escape : ∀ b, ∃ N, ∀ i ≥ N, Rougher b (u i))
    (b : ℕ) (start : u 0 ≤ b) :
    ∃ j, ¬ Rougher b (u j) ∧ ¬ (u j).Prime ∧ b < 2^(u j).log2 ∧
      (∀ q : ℕ, q.Prime → q ∣ u (j+1) → b < q → q < 2^(u j).log2) ∧
      ∀ i > j, Rougher b (u i) := by
  classical
  have h := escape b
  let N := Nat.find h
  have late : ∀ i ≥ N, Rougher b (u i) := Nat.find_spec h
  have pos : 0 < N := by
    by_contra! bad
    obtain ⟨q,_,dv,gt⟩ := late 0 bad
    exact gt.not_ge ((Nat.le_of_dvd (lt_trans Nat.zero_lt_one (valid 0).1) dv).trans start)
  let j := N - 1
  have old : ¬ Rougher b (u j) := by
    intro e
    apply Nat.find_min h (show j < N by unfold j; omega)
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact e
    · exact late i (by unfold j at lt; omega)
  have future : ∀ i > j, Rougher b (u i) := fun i hi => late i (by unfold j at hi; omega)
  obtain ⟨hx,odd,step,f⟩ := valid j
  obtain ⟨composite,size,bound⟩ := cross hx odd step f
    (Nat.zero_lt_one.trans (valid (j+1)).1) old (future _ (Nat.lt_succ_self j))
  exact ⟨j,old,composite,size,bound,future⟩

#print axioms boundary
end Rise
