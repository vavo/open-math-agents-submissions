import Base
namespace OMA.S_mse_1022617
variable {a : ℕ → Option ℕ} {L i : ℕ}

structure Safe (a : ℕ → Option ℕ) (L : ℕ) : Prop where
  head : a 0 = some 1
  bit : ∀ i, 0 < i → i ≤ L → a i = some 0 ∨ a i = some 2
  last : a L = some 2
  prev : 1 < L → a (L-1) = some 0

lemma Safe.hit (s : Safe a L) (hi : i < L) {v : ℕ} (ai : a i = some v)
    (lo : 1 ≤ v) (up : v ≤ 2) : nextRow a i = some (2-v) := by
  classical
  have w : ∃ j, i < j ∧ ∃ x, a j = some x ∧ v ≤ x := ⟨L,hi,2,s.last,up⟩
  have b := Nat.find_min' w (m := L) ⟨hi,2,s.last,up⟩
  obtain ⟨h,x,hx,u⟩ := Nat.find_spec w
  rcases s.bit _ (by omega) b with e|e
  · rw [e] at hx
    simp at hx
    omega
  · simp [nextRow,ai,w,e]

lemma zero_left (h : a i = some 0) {v : ℕ} (n : a (i+1) = some v) :
    nextRow a i = some v := by
  classical
  have w : ∃ j, i < j ∧ ∃ x, a j = some x ∧ 0 ≤ x := ⟨i+1,by omega,v,n,by omega⟩
  have b := Nat.find_min' w (m := i+1) ⟨by omega,v,n,by omega⟩
  have l := (Nat.find_spec w).1
  have eq : Nat.find w = i+1 := by omega
  unfold nextRow
  rw [h]
  simp only [dif_pos w,eq,n,Option.map_some,Nat.sub_zero]

lemma Safe.first (s : Safe a L) : nextRow a 0 = some 1 := by
  have p : 0 < L := by
    by_contra! b
    have e := s.last
    rw [show L = 0 by omega,s.head] at e
    contradiction
  exact s.hit p s.head (by decide) (by decide)

lemma Safe.shift (s : Safe a (L+1)) (hl : 0 < L) : Safe (nextRow a) L := by
  have tail : a L = some 0 := s.prev (by omega)
  constructor
  · exact s.first
  · intro j hj le
    rcases s.bit j hj (by omega) with h|h
    · rcases s.bit (j+1) (by omega) (by omega) with e|e
      · exact Or.inl (zero_left h e)
      · exact Or.inr (zero_left h e)
    · exact Or.inl (s.hit (by omega) h (by decide) (by decide))
  · exact zero_left tail s.last
  · intro l
    rcases s.bit (L-1) (by omega) (by omega) with h|h
    · exact zero_left h (by rwa [Nat.sub_add_cancel hl])
    · exact s.hit (by omega) h (by decide) (by decide)
end OMA.S_mse_1022617
