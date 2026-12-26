import Charge
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

/-- Only trial columns one and two, with a witness no lower than its trial. -/
def Short (T : ℕ → ℕ → ℕ) (m H v : ℕ) : Prop :=
  ∃ i j k, i ≤ v ∧ v+1 ≤ i+H ∧ j ≤ i ∧ k ≤ j ∧ (k=1 ∨ k=2) ∧
    rowFrom T (v+1) m k = T i j

theorem dropScore (h : IsZorach T) {m H v : ℕ} (s : Short T m H v)
    (vp : 1 ≤ v) (large : 10*m < T (v-1) 0) :
    ∃ u, u < v ∧ v ≤ u+H ∧ 5*score T u + T (v-1) 0 ≤ 5*score T v + 10*m := by
  obtain ⟨i,j,k,iv,lag,ji,kj,eq,hit⟩ := s
  have q : T (v-1) 0 ≤ score T v := by unfold score;omega
  rcases eq with rfl|rfl
  · have := payOne h kj ji hit
    have il : i < v := by
      by_contra!
      have e : i=v := by omega
      subst i
      omega
    exact ⟨i,il,by omega,by omega⟩
  · have := payTwo h kj ji vp hit
    by_cases a : score T (i-1) ≤ score T i
    · exact ⟨i-1,by omega,by omega,by omega⟩
    · have il : i < v := by
        by_contra!
        have e : i=v := by omega
        subst i
        omega
      exact ⟨i,il,by omega,by omega⟩

#print axioms dropScore
end OMA.S_oeis_a035312
