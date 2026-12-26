import Small
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

def Near (T : ℕ → ℕ → ℕ) (m H v : ℕ) : Prop :=
  ∃ i j k, i ≤ v ∧ v+1 ≤ i+H ∧ j ≤ i ∧ k ≤ j ∧ (k=1 ∨ k=2) ∧
    (k=1 → j=1 → v+1 ≤ i+4) ∧ rowFrom T (v+1) m k = T i j

/-- If the score is near the local lower bound, the witness is forced. -/
theorem pin (h : IsZorach T) {m H v L : ℕ} (s : Near T m H v)
    (v3 : 3 ≤ v) (large : 10*m < T (v-1) 0) (cut : 100*m < L)
    (floor : ∀ u ≤ v, v ≤ u+H+2 → L ≤ score T u)
    (cap : 20*score T v ≤ 21*L) :
    score T (v-3) ≤ score T v ∧ 10*T (v-1) 0 ≤ L ∧ 5*T v 0 ≥ 2*L := by
  obtain ⟨i,j,k,iv,gap,ji,kj,e,adj,hit⟩ := s
  have lo := floor i iv (by omega)
  have lop := floor (i-1) (by omega) (by omega)
  rcases e with rfl|rfl
  · have pay := payOne h kj ji hit
    have tight : 10*T (v-1) 0 ≤ L := by omega
    have big : 5*T v 0 ≥ 2*L := by
      have a := floor v le_rfl (by omega)
      unfold score at a
      omega
    refine ⟨?_,tight,big⟩
    have same : j=1 := by
      by_contra!
      have extra := oldTwo h (show 2 ≤ j by omega) ji
      simp only [rowFrom,Nat.add_sub_cancel] at hit
      unfold score at lo lop cap pay
      rw [show i-1-1=i-2 by omega] at lop
      omega
    have l := adj rfl same
    have q : i = v-3 := by
      have p := floor (v-1) (by omega) (by omega)
      by_contra!
      rcases (show i = v ∨ i = v-1 ∨ i = v-2 by omega) with he|he|he
      · subst i;omega
      · subst i
        unfold score at lo
        omega
      · subst i
        unfold score at p pay cap
        rw [show v-1-1=v-2 by omega] at p
        omega
    rw [← q]
    omega
  · have := payTwo h kj ji (by omega) hit
    omega
#print axioms pin
end OMA.S_oeis_a035312
