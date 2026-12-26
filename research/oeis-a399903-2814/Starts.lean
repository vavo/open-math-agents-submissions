import Gaps
namespace OMA.S_oeis_a399903
variable {a c : ℕ → ℕ → ℕ} {r i : ℕ}

lemma first (h : IsConstruction a c) (r : ℕ) :
    (a r 0 = 1 ∧ Available a r 1) ∨
     (IsLeast {x | Helper a r 0 1 x} (a r 0) ∧ ¬ Available a r 1) := by
  have g := h.2 r 0
  simp only [h.1] at g
  obtain ⟨k,hk,d,e⟩ := g
  have lo := hk.1.1
  have hi : k ≤ 1 := hk.2 (show Fresh (a r) 0 1 by simp [Fresh])
  have eq : k = 1 := by omega
  subst k
  simp only [sumPrefix, Finset.range_zero, Finset.sum_empty, zero_add] at d e
  by_cases ok : Available a r 1
  · exact Or.inl ⟨(d ok).1,ok⟩
  · exact Or.inr ⟨(e ok).1,ok⟩

lemma start_mono (h : IsConstruction a c) (ri : r ≤ i) : a r 0 ≤ a i 0 := by
  rcases first h r with ⟨u,_⟩|⟨u,bad⟩
  · rw [u]; exact (valid h i 0).1
  have shr {y : ℕ} (v : Available a i y) : Available a r y :=
    fun j hj => v j (lt_of_lt_of_le hj ri)
  rcases first h i with ⟨_,v⟩|⟨v,_⟩
  · exact (bad (shr v)).elim
  · exact u.2 ⟨⟨v.1.1.1,by simp⟩,v.1.2.1,shr v.1.2.2.1,shr v.1.2.2.2⟩

def future (a : ℕ → ℕ → ℕ) (r y : ℕ) :=
  y = 0 ∨ (a r 0 ≤ y ∧ Available a r y)

lemma futurePrefix (h : IsConstruction a c) (ri : r ≤ i) (t : ℕ) :
    future a r (sumPrefix a i t) := by
  cases t with
  | zero => exact Or.inl (by simp [sumPrefix])
  | succ t =>
    have m := (increasing h i).monotone (show 1 ≤ t+1 by omega)
    have e : sumPrefix a i 1 = a i 0 := by simp [sumPrefix]
    rw [e] at m
    exact Or.inr ⟨(start_mono h ri).trans m,
      fun j hj => (valid h i t).2 j (lt_of_lt_of_le hj ri)⟩

#print axioms futurePrefix
end OMA.S_oeis_a399903
