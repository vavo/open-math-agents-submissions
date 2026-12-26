import Window
namespace OMA.S_oeis_a035312
variable {T : ℕ → ℕ → ℕ}

lemma liftTrial {n x y : ℕ} (hxy : x ≤ y) (k : ℕ) :
    rowFrom T n x k ≤ rowFrom T n y k := by
  induction k with
  | zero => exact hxy
  | succ k ih => rw [rowFrom,rowFrom];exact Nat.add_le_add_right ih _

theorem narrow (h : IsZorach T) (n x : ℕ) (hx : 0 < x) (lt : x < T (n+2) 0)
    (missing : ∀ i ≤ n+1, ∀ j ≤ i, x ≠ T i j)
    (g : Guard T (n+1)) (first : ∀ i ≤ n+1, T i 0 < x + T (n+1) 0)
    (upper : ∀ k < n+1, T (n+2) k < T (n+1) (k+1)) :
    ∃ k i j, 0 < k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ n ∧ rowFrom T (n+2) x k = T i j := by
  have low : ∀ k ≤ n+2, ∀ i ≤ n+1, ∀ j ≤ i,
      rowFrom T (n+2) x k = T i j → 0 < k ∧ k ≤ j := by
    intro k _ i hi j hj e
    have kp : 0 < k := by
      by_contra! hz
      rw [show k=0 by omega, rowFrom] at e
      exact missing i hi j hj e
    refine ⟨kp,?_⟩
    by_contra! hjk
    have a := trialBound h g first j i hi hj
    have mono : ∀ b c, b ≤ c → rowFrom T (n+2) x b ≤ rowFrom T (n+2) x c := by
      intro b c hc
      induction hc with
      | refl => exact le_rfl
      | step _ ih => rw [rowFrom];omega
    have := mono (j+1) k hjk
    exact (ne_of_lt (lt_of_lt_of_le a this)) e.symm
  have bad := (h (n+2)).2.1 x lt
  unfold Admissible at bad
  simp only [show 1 ≤ x by omega,true_and] at bad
  push Not at bad
  obtain ⟨k,hk,i,hi,j,hj,e⟩ := bad
  obtain ⟨kp,kj⟩ := low k hk i (by omega) j hj e
  by_cases hlast : i = n+1
  · subst i
    have v := liftTrial (T:=T) (n:=n+2) lt.le k
    rw [← (h (n+2)).2.2 k hk,e] at v
    have jk : k = j := by
      by_contra hne
      have z := upper k (by omega)
      rcases Nat.eq_or_lt_of_le (show k+1 ≤ j by omega) with hz|hz
      · rw [hz] at z;omega
      · have := rowIncreasing h (n+1) (k+1) j hz hj
        omega
    subst j
    cases k with
    | zero => omega
    | succ k =>
      have eq := (paired h (show k ≤ n by omega) x).mp e
      have p := low k (by omega) n (by omega) k (by omega) eq
      exact ⟨k,n,k,p.1,le_rfl,by omega,le_rfl,eq⟩
  · exact ⟨k,i,j,kp,kj,hj,by omega,e⟩

#print axioms narrow
end OMA.S_oeis_a035312
