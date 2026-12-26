import Base
namespace OMA.S_oeis_a399903

variable {a c : ℕ → ℕ → ℕ}

lemma step (h : IsConstruction a c) (r b : ℕ) :
    let j := c r b
    ∃ k, IsLeast {x | Fresh (a r) j x} k ∧
     ((a r j = k ∧ c r (b+1) = j+1 ∧ Available a r (sumPrefix a r j+k)) ∨
      (Helper a r j k (a r j) ∧ a r (j+1) = k ∧ c r (b+1) = j+2)) := by
  intro j
  obtain ⟨k,hk,d,e⟩ := h.2 r b
  refine ⟨k,hk,?_⟩
  by_cases ok : Available a r (sumPrefix a r j+k)
  · exact Or.inl ⟨(d ok).1,(d ok).2,ok⟩
  · exact Or.inr ⟨(e ok).1.1,(e ok).2⟩

lemma covers (h : IsConstruction a c) (r t : ℕ) :
    ∃ b, c r b ≤ t ∧ t < c r (b+1) := by
  have up (b : ℕ) : c r b < c r (b+1) := by
    obtain ⟨_,_,⟨_,he,_⟩|⟨_,_,he⟩⟩ := step h r b <;> omega
  induction t with
  | zero => exact ⟨0,by simp [h.1],by simpa [h.1] using up 0⟩
  | succ t ih =>
    obtain ⟨b,hb,hu⟩ := ih
    by_cases e : t+1 < c r (b+1)
    · exact ⟨b,by omega,e⟩
    · exact ⟨b+1,by omega,by have := up (b+1); omega⟩

lemma add (a : ℕ → ℕ → ℕ) (r j : ℕ) :
    sumPrefix a r (j+1) = sumPrefix a r j + a r j := Finset.sum_range_succ _ _

lemma valid (h : IsConstruction a c) (r t : ℕ) :
    0 < a r t ∧ Available a r (sumPrefix a r (t+1)) := by
  obtain ⟨b,hb,hu⟩ := covers h r t
  obtain ⟨k,hk,⟨e,hc,hv⟩|⟨g,e,hc⟩⟩ := step h r b
  · have et : t = c r b := by omega
    rw [et,add,e]
    exact ⟨hk.1.1,hv⟩
  · rcases show t = c r b ∨ t = c r b+1 by omega with et|et
    · rw [et,add]
      exact ⟨g.1.1,g.2.2.1⟩
    · rw [et,add,add,e]
      exact ⟨hk.1.1,g.2.2.2⟩

lemma increasing (h : IsConstruction a c) (r : ℕ) : StrictMono (sumPrefix a r) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [add]
  exact Nat.lt_add_of_pos_right (valid h r t).1

end OMA.S_oeis_a399903
