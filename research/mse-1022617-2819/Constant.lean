import Tail
namespace OMA.S_mse_1022617
variable {a : ℕ → Option ℕ} {N c : ℕ}

theorem slopes (all : ∀ i ≥ N, a i ≠ none)
    (out : ∀ i ≥ N, nextRow a i = some c) (i : ℕ) (hi : N ≤ i) :
    val a (i+1) ≤ val a i+c ∧ (0<c → val a (i+1) = val a i+c) := by
  obtain ⟨j,hj,e,low⟩ := source (out i hi)
  rcases eq_or_lt_of_le (show i+1 ≤ j from hj) with h|h
  · rw [h];exact ⟨e.le,fun _ => e⟩
  have bd := low (i+1) (by omega) h (all _ (by omega))
  refine ⟨by omega,?_⟩
  intro pos
  have t := low (j-1) (by omega) (by omega) (all _ (by omega))
  obtain ⟨k,lk,eq,u⟩ := source (out (j-1) (by omega))
  rcases eq_or_lt_of_le (show j≤k by omega) with hk|hk
  · rw [← hk] at eq;omega
  · have := u j (by omega) hk (all _ (by omega))
    omega

theorem backwards (s : FullTail a) (out : ∃ N, ∀ i ≥ N, nextRow a i = some 0) :
    ∃ c N, ∀ i ≥ N, a i = some c := by
  classical
  obtain ⟨A,h⟩ := s
  obtain ⟨B,b⟩ := out
  let N := max A B
  have l : A ≤ N := le_max_left ..
  have u : B ≤ N := le_max_right ..
  have mono : ∀ i ≥ N, val a (i+1) ≤ val a i :=
    fun i hi => (slopes (N:=N) (fun j hj => h j (l.trans hj)) (fun j hj => b j (u.trans hj)) i hi).1
  have e : ∃ c, ∃ i ≥ N, val a i=c := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,hi,v⟩ := Nat.find_spec e
  refine ⟨Nat.find e,i,?_⟩
  intro j hj
  have le : val a j ≤ Nat.find e := by
    induction j, hj using Nat.le_induction with
    | base => exact v.le
    | succ j hj ih => exact (mono j (hi.trans hj)).trans ih
  have eq := le.antisymm (Nat.find_min' e ⟨j,hi.trans hj,rfl⟩)
  cases w : a j with
  | none => exact (h j (l.trans (hi.trans hj)) w).elim
  | some x => unfold val at eq;rw [w,Option.getD_some] at eq;exact congrArg some eq

theorem no_constant (sc : Scales) (r : ℕ) (out : ∀ i ≥ N, row (r+2) i = some c) : c=0 := by
  by_contra! ne
  obtain ⟨B,h⟩ := full (r+1)
  let K := max B N
  have b : B ≤ K := le_max_left ..
  have n : N ≤ K := le_max_right ..
  rw [advance (r+1)] at out
  have grow : ∀ i ≥ K, i ≤ val (row (r+1)) i + K := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have u := (slopes (N:=K) (fun j hj => h j (b.trans hj))
        (fun j hj => out j (n.trans hj)) i hi).2 (Nat.pos_of_ne_zero ne)
      omega
  obtain ⟨i,hi,l⟩ := slow sc r K
  exact (grow i hi.le).not_gt l

#print axioms no_constant
end OMA.S_mse_1022617
