import Blocks
namespace OMA.S_oeis_a399903
variable {a c : ℕ → ℕ → ℕ} {r i X d : ℕ}

def Free (a : ℕ → ℕ → ℕ) (r y : ℕ) := y = 0 ∨ Available a r y

lemma freePrefix (h : IsConstruction a c) (ri : r ≤ i) (t : ℕ) :
    Free a r (sumPrefix a i t) := by
  cases t with
  | zero => exact Or.inl (by simp [sumPrefix])
  | succ t =>
    exact Or.inr (fun j hj => (valid h i t).2 j (lt_of_lt_of_le hj ri))

/-- The target in the block reaching X cannot exceed any missing earlier distance. -/
lemma bound (h : IsConstruction a c) {F : ℕ → Prop} (cover : ∀ t, F (sumPrefix a i t)) {b k : ℕ}
    (hk : IsLeast {x | Fresh (a i) b x} k) (lt : sumPrefix a i b < X)
    (pos : 0 < d)
    (gap : ∀ u, u+d < X → F u → ¬ F (u+d)) :
    k ≤ d := by
  apply hk.2
  refine ⟨pos, fun t ht e => ?_⟩
  have g := (increasing h i).monotone (show t+1 ≤ b from ht)
  have q := cover (t+1)
  rw [add,e] at g q
  exact gap _ (lt_of_le_of_lt g lt) (cover t) q

theorem hole (h : IsConstruction a c) {F : ℕ → Prop}
    (cover : ∀ i, r ≤ i → ∀ t, F (sumPrefix a i t)) (hx : Available a r X) (pos : 0 < d)
    (gap : ∀ u, u+d < X → F u → ¬ F (u+d))
    (left : ∀ k, 0 < k → k ≤ d → ∀ u, u+k = X → ¬ F u)
    (right : ∀ k, 0 < k → k ≤ d → ¬ F (X+k)) :
    ∀ i t : ℕ, 0 < t → sumPrefix a i t ≠ X := by
  intro i t ht e
  rcases lt_or_ge i r with lt|ri
  · exact hx i lt t ht e
  obtain ⟨b,hb,hu⟩ := covers h i (t-1)
  have p : sumPrefix a i (c i b) < X := by
    rw [← e]
    exact increasing h i (by omega)
  obtain ⟨k,hk,cs⟩ := step h i b
  have kd := bound h (cover i ri) hk p pos gap
  rcases cs with ⟨v,w,_⟩|⟨_,v,w⟩
  · rw [show t = c i b + 1 by omega,add,v] at e
    exact left k hk.1.1 kd _ e (cover i ri _)
  · rcases show t = c i b + 1 ∨ t = c i b + 2 by omega with a1|a2
    · have f := cover i ri (c i b+1+1)
      rw [add,v,← a1,e] at f
      exact right k hk.1.1 kd f
    · rw [a2,show c i b+2 = (c i b+1)+1 from rfl,add,v] at e
      exact left k hk.1.1 kd _ e (cover i ri _)

#print axioms hole
end OMA.S_oeis_a399903
