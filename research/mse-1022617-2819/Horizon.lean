import Shield
namespace OMA.S_mse_1022617

lemma advance (r : ℕ) : row (r+1) = nextRow (row r) := by
  rw [row,Function.iterate_succ_apply',row]

theorem horizon {r L : ℕ} (s : Safe (row r) L) :
    ∀ j ≤ L, row (r+j) 0 = some 1 := by
  induction L generalizing r with
  | zero =>
    intro j h
    rw [show j=0 by omega]
    exact s.head
  | succ L ih =>
    intro j hj
    cases j with
    | zero => exact s.head
    | succ j =>
      rw [show r+(j+1)=r+1+j by omega]
      by_cases h : 0 < L
      · exact ih (r:=r+1) (by rw [advance];exact s.shift h) j (by omega)
      · rw [show j=0 by omega,Nat.add_zero,advance]
        exact s.first

theorem cover (f : ℕ → ℕ) (base : f 0=1) (grow : StrictMono f)
    (patch : ∀ j, ∃ L, Safe (row (f j)) L ∧ f (j+1) ≤ f j + L + 1) :
    ∀ r : ℕ, 0 < r → ∃ i : ℕ, row r i = some 1 ∧ ∀ j < i, row r j = none := by
  intro r hr
  have ex : ∃ j, r < f j := ⟨r+1, by have : r+1 ≤ f (r+1) := grow.id_le (r+1);omega⟩
  obtain ⟨j,h⟩ : ∃ j, Nat.find ex = j+1 := by
    have m := Nat.find_spec ex
    cases he : Nat.find ex with
    | zero => rw [he,base] at m;omega
    | succ i => exact ⟨i,rfl⟩
  have low := Nat.find_min ex (show j < Nat.find ex by omega)
  have up := Nat.find_spec ex
  rw [h] at up
  obtain ⟨L,s,b⟩ := patch j
  have v := horizon s (r-f j) (by omega)
  rw [show f j+(r-f j)=r by omega] at v
  exact ⟨0,v,by intro t ht;omega⟩

#print axioms horizon
#print axioms cover
end OMA.S_mse_1022617
