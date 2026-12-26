import Pulse
namespace OMA.S_mse_1022617
variable {r L x y z : ℕ}

lemma change {i j k : ℕ} (s : Pulse r (L+1) x y z) (hl : 0 < L)
    (ok : 0 < z ∧ x ≤ z ∧ y ≤ z ∧ (0 < x ∨ y = 0))
    (eq : ((if x = 0 then z else x)-1)=i ∧ ((if x ≤ y then y else z)-x)=j ∧ z-y=k) :
    Pulse (r+1) L i j k := by
  rw [← eq.1,← eq.2.1,← eq.2.2]
  exact s.step hl ok

theorem cycle {u : ℕ} (s : Pulse r (L+6) u 0 (x+7)) (hu : u=0 ∨ u=x+7) (hl : 0<L) :
    Pulse (r+6) L (x+1) 0 (x+1) := by
  have s1 : Pulse (r+1) (L+5) (x+6) 0 (x+7) :=
    by rcases hu with rfl|rfl <;> exact change s (by omega) (by omega) (by simp)
  have s2 : Pulse (r+2) (L+4) (x+5) 1 (x+7) :=
    change s1 (by omega) (by omega) (by split_ifs <;> first | contradiction | omega)
  have s3 : Pulse (r+3) (L+3) (x+4) 2 (x+6) :=
    change s2 (by omega) (by omega) (by split_ifs <;> first | contradiction | omega)
  have s4 : Pulse (r+4) (L+2) (x+3) 2 (x+4) :=
    change s3 (by omega) (by omega) (by split_ifs <;> first | contradiction | omega)
  have s5 : Pulse (r+5) (L+1) (x+2) 1 (x+2) :=
    change s4 (by omega) (by omega) (by split_ifs <;> first | contradiction | omega)
  exact change s5 hl (by omega) (by split_ifs <;> first | contradiction | omega)

lemma gain (s : Pulse r L 0 1 z) : Safe (row r) (L+2) := by
  refine ⟨s.head,?_,s.two,fun _ => s.one⟩
  intro i hi le
  rcases show i≤L ∨ i=L+1 ∨ i=L+2 by omega with h|h|h
  · exact s.bit i hi h
  · rw [h];exact Or.inl s.one
  · rw [h];exact Or.inr s.two

lemma gain3 {u : ℕ} (s : Pulse r L u 0 1) (hu : u=0 ∨ u=1) : Safe (row r) (L+3) := by
  refine ⟨s.head,?_,s.three,fun _ => s.two⟩
  intro i hi le
  rcases show i≤L ∨ i=L+1 ∨ i=L+2 ∨ i=L+3 by omega with h|h|h|h
  · exact s.bit i hi h
  · rw [h,s.one];rcases hu with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [h];exact Or.inl s.two
  · rw [h];exact Or.inr s.three

#print axioms cycle
end OMA.S_mse_1022617
