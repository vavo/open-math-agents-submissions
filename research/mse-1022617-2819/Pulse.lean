import Horizon
namespace OMA.S_mse_1022617
variable {a : ℕ → Option ℕ} {i j v w : ℕ}

lemma pick (p : a i = some v) (q : a j = some w) (b : i < j) (u : v ≤ w)
    (gap : ∀ k, i < k → k < j → ∃ z, a k = some z ∧ z < v) :
    nextRow a i = some (w-v) := by
  classical
  have e : ∃ k, i < k ∧ ∃ z, a k = some z ∧ v ≤ z := ⟨j,b,w,q,u⟩
  have ub := Nat.find_min' e (m:=j) ⟨b,w,q,u⟩
  obtain ⟨h,z,hz,uz⟩ := Nat.find_spec e
  have t : Nat.find e = j := by
    by_contra n
    obtain ⟨z',e',lt⟩ := gap _ h (by omega)
    rw [hz] at e'
    have := Option.some.inj e'
    omega
  unfold nextRow
  rw [p]
  simp only [dif_pos e,t,q,Option.map_some]

structure Pulse (r L x y z : ℕ) : Prop extends Safe (row r) L where
  one : row r (L+1) = some (2*x)
  two : row r (L+2) = some (2*y)
  three : row r (L+3) = some (2*z)

variable {r L x y z : ℕ}

lemma Pulse.step (s : Pulse r (L+1) x y z) (hl : 0 < L)
    (ok : 0 < z ∧ x ≤ z ∧ y ≤ z ∧ (0 < x ∨ y = 0)) :
    Pulse (r+1) L ((if x = 0 then z else x)-1)
      ((if x ≤ y then y else z)-x) (z-y) := by
  have aa := s.one
  have bb := s.two
  have cc := s.three
  refine ⟨by rw [advance];exact s.toSafe.shift hl,?_,?_,?_⟩
  · rw [advance]
    split
    · rename_i h
      have hy : y=0 := by omega
      rw [h] at aa
      rw [hy] at bb
      rw [show 2*(z-1)=2*z-2 by omega]
      apply pick s.last cc (by omega) (by omega)
      intro j hj uj
      rcases show j=L+1+1 ∨ j=L+1+2 by omega with e|e
      · exact ⟨_,e.symm ▸ aa,by omega⟩
      · exact ⟨_,e.symm ▸ bb,by omega⟩
    · rw [show 2*(x-1)=2*x-2 by omega]
      exact pick s.last aa (by omega) (by omega) (by intros;omega)
  · rw [advance]
    split
    · rw [show 2*(y-x)=2*y-2*x by omega]
      exact pick aa bb (by omega) (by omega) (by intros;omega)
    · rw [show 2*(z-x)=2*z-2*x by omega]
      apply pick aa cc (by omega) (by omega)
      intro j hj uj
      rw [show j=L+1+2 by omega]
      exact ⟨_,bb,by omega⟩
  · rw [advance,show 2*(z-y)=2*z-2*y by omega]
    exact pick bb cc (by omega) (by omega) (by intros;omega)
end OMA.S_mse_1022617
