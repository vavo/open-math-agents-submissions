import Front
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1

namespace Trail

def Follows (a d b e : ℤ) (r n : ℕ) : Prop :=
  (∀ i ≤ n, aSeq b e (r+i) = aSeq a d i) ∧
  (∀ i < n, dSeq b e (r+i+1) = dSeq a d (i+1))

theorem liftRun {a d b e : ℤ} {r n : ℕ} (start : aSeq b e r = a)
    (covers : d = 0 ∨ ∃ j ≤ r, dSeq b e j = d)
    (va : ∀ i < n, ∀ j ≤ r, aSeq b e j ≠ aSeq a d (i+1))
    (vd : ∀ i < n, ∀ j ≤ r, dSeq b e j ≠ dSeq a d (i+1)) :
    Follows a d b e r n := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [Nat.add_zero,start,a_zero]
    · intro i hi; omega
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun i hi => va i (by omega)) (fun i hi => vd i (by omega))
    have eqn := u n le_rfl
    have heq : aSeq b e (r+n+1) = aSeq a d (n+1) := by
      apply le_antisymm
      · by_contra! h
        have hV : ∀ j ≤ r+n, aSeq b e j ≠ aSeq a d (n+1) := by
          intro j hj
          by_cases l : j ≤ r
          · exact va n (by omega) j l
          obtain ⟨k,rfl⟩ : ∃ k, j = r+k := ⟨j-r,by omega⟩
          rw [u k (by omega)]
          exact a_fresh a d n k (by omega)
        obtain ⟨j,hj,hb⟩ := Front.skip (a_pos a d n) hV h
        rw [eqn, ← d_succ] at hb
        by_cases l : j ≤ r
        · exact vd n (by omega) j l hb
        obtain ⟨k,rfl⟩ : ∃ k, j = r+k+1 := ⟨j-r-1,by omega⟩
        rw [v k (by omega)] at hb
        exact d_fresh a d n (k+1) (by omega) hb
      · by_contra! h
        have hV : ∀ j ≤ n, aSeq a d j ≠ aSeq b e (r+n+1) := by
          intro j hj
          rw [← u j hj]
          exact a_fresh b e (r+n) (r+j) (by omega)
        obtain ⟨j,hj,hb⟩ := Front.skip (a_pos b e (r+n)) hV h
        rw [← eqn, ← d_succ] at hb
        cases j with
        | zero =>
          rw [d_zero] at hb
          rcases covers with hd | ⟨k,hk,hh⟩
          · rw [d_succ] at hb
            have := a_fresh b e (r+n) (r+n) le_rfl
            omega
          · exact d_fresh b e (r+n) k (by omega) (hh.trans hb)
        | succ k =>
          rw [← v k (by omega)] at hb
          exact d_fresh b e (r+n) (r+k+1) (by omega) hb
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact heq
      · exact u i (by omega)
    · intro i hi
      by_cases h : i = n
      · subst i; rw [d_succ,d_succ,heq,eqn]
      · exact v i (by omega)
#print axioms liftRun
end Trail
