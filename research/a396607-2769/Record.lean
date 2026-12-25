import Spiral
namespace OMA.S_oeis_a396607

lemma starts {v : ℕ} (p : 0 < v) (s : ℕ) : OneAt s v s := by
  exact ⟨0, Nat.zero_lt_succ _, rfl, Nat.testBit_log2 (by omega)⟩

lemma power {s k i : ℕ} : OneAt s (2^k) i ↔ i = s := by
  constructor
  · rintro ⟨j,h,e,t⟩
    unfold bitLength at h t
    rw [Nat.log2_two_pow] at h
    rw [Nat.log2_two_pow,Nat.testBit_two_pow,decide_eq_true_eq] at t
    omega
  · intro h
    subst i
    exact starts (Nat.two_pow_pos _) _

theorem erase {a : ℕ → ℕ} {n : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n)) :
    a n = 2^(a n).log2 ∨ ∃ j < n, a j = 2^(a n).log2 := by
  have h : Eligible a n (a n) := g.1
  have p := h.1
  by_cases old : ∃ j < n, a j = 2^(a n).log2
  · exact Or.inr old
  left
  apply Nat.le_antisymm _ ((Nat.le_log2 (by omega)).mp (Nat.le_refl _))
  apply g.2
  refine ⟨Nat.two_pow_pos _,fun j hj eq => old ⟨j,hj,eq⟩,?_⟩
  intro i hi j hj
  apply h.2.2
  · rcases hi with z|z|z
    · exact .inl z
    · have f := power.mp z
      exact .inr (.inl (f.symm ▸ starts p _))
    · simp only [bitLength,Nat.log2_two_pow] at z
      exact .inr (.inr z)
  · rcases hj with z|z|z
    · exact .inl z
    · have f := power.mp z
      exact .inr (.inl (f.symm ▸ starts p _))
    · simp only [bitLength,Nat.log2_two_pow] at z
      exact .inr (.inr z)

theorem record {a : ℕ → ℕ} {n : ℕ}
    (g : IsLeast {v | Eligible a n v} (a n))
    (long : ∀ j < n, bitLength (a j) < bitLength (a n)) :
    a n = 2^(a n).log2 ∧
    ∀ i, OneAt (bitOffset a n) (a n) i ↔ i = bitOffset a n := by
  rcases erase g with e|⟨j,hj,e⟩
  · refine ⟨e,?_⟩
    intro i
    rw [e,power]
  · have b := long j hj
    simp [e,bitLength] at b

#print axioms record
end OMA.S_oeis_a396607
