import Slow
namespace OMA.S_mse_1022617
variable {a : ℕ → Option ℕ} {i j c : ℕ}

def FullTail (a : ℕ → Option ℕ) := ∃ N, ∀ i ≥ N, a i ≠ none

lemma next_exists (hi : a i ≠ none) (hj : a j ≠ none) (lt : i < j)
    (le : val a i ≤ val a j) : nextRow a i ≠ none := by
  classical
  cases e : a i with
  | none => contradiction
  | some x =>
    cases f : a j with
    | none => contradiction
    | some y =>
      have ex : ∃ k, i < k ∧ ∃ w, a k=some w ∧ x ≤ w :=
        ⟨j,lt,y,f,by simpa [val,e,f] using le⟩
      obtain ⟨_,v,hv,_⟩ := Nat.find_spec ex
      unfold nextRow
      rw [e]
      simp only [dif_pos ex,hv,Option.map_some,ne_eq,reduceCtorEq,not_false_eq_true]

theorem full (r : ℕ) : FullTail (row r) := by
  induction r with
  | zero => exact ⟨0,fun i _ => by simp [row]⟩
  | succ r ih =>
    obtain ⟨N,s⟩ := ih
    rw [advance]
    unfold FullTail
    by_contra! f
    let P := fun x => ∃ i ≥ N, nextRow (row r) i = none ∧ val (row r) i = x
    classical
    obtain ⟨i,hi,e⟩ := f N
    have ex : ∃ x, P x := ⟨_,i,hi,e,rfl⟩
    obtain ⟨k,hk,b,h⟩ := Nat.find_spec ex
    obtain ⟨j,hj,v⟩ := f (k+1)
    have nj : N≤j := by omega
    apply next_exists (s k hk) (s j nj) (by omega) _ b
    rw [h]
    exact Nat.find_min' ex ⟨j,nj,v,rfl⟩

lemma source (e : nextRow a i = some c) :
    ∃ j, i<j ∧ val a j=val a i+c ∧ ∀ k, i<k → k<j → a k ≠ none → val a k < val a i := by
  classical
  unfold nextRow at e
  cases h : a i with
  | none => simp [h] at e
  | some x =>
    rw [h] at e
    dsimp only at e
    split at e
    next q =>
      obtain ⟨l,w,b,u⟩ := Nat.find_spec q
      refine ⟨Nat.find q,l,?_,?_⟩
      · simp [b] at e
        simp only [val,b,h,Option.getD_some]
        omega
      · intro k lk uk nk
        cases f : a k with
        | none => contradiction
        | some y =>
          have n := Nat.find_min q uk
          have : y < x := by
            by_contra! ge
            exact n ⟨lk,y,f,ge⟩
          simpa [val,f,h]
    next => contradiction

end OMA.S_mse_1022617
