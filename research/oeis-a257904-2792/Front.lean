import Core
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1

namespace Front
variable {a d x : ℤ} {n : ℕ}

theorem skip (hx : 0 < x) (hf : ∀ i ≤ n, aSeq a d i ≠ x)
    (hy : x < aSeq a d (n+1)) :
    ∃ i ≤ n, dSeq a d i = x - aSeq a d n := by
  by_contra! h
  obtain ⟨m,hm,_,_,_,hmin⟩ := step_spec a d n
  have e : 1 + ((x-1).toNat : ℤ) = x := by omega
  have l := hmin (x-1).toNat (e.symm ▸ h) (e.symm ▸ hf)
  omega

theorem earlier (hd : 0 ≤ d) (hx : 0 < x) (hf : ∀ i ≤ n, aSeq a d i ≠ x)
    (hy : x < aSeq a d (n+1)) (hz : x < aSeq a d n) :
    ∃ j < n, aSeq a d (j+1) < x ∧ dSeq a d (j+1) ≤ x - aSeq a d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨i, hi, he⟩ := skip hx hf hy
    cases i with
    | zero => rw [d_zero] at he; omega
    | succ i =>
      have hstep := d_succ a d i
      have hne := hf _ hi
      by_cases h : aSeq a d (i+1) < x
      · exact ⟨i, by omega,h,he.le⟩
      obtain ⟨j,hj,hu,hv⟩ := ih i (by omega) (fun t ht => hf t (by omega)) (by omega) (by omega)
      exact ⟨j,by omega,hu,by omega⟩

theorem record
    (hr : ∀ i ≤ n, dSeq a d (n+1) < dSeq a d i)
    (hx : 0 < x) (hy : x < aSeq a d (n+1)) : ∃ i ≤ n, aSeq a d i = x := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := skip hx h hy
  have := hr i hi
  have := d_succ a d n
  omega

#print axioms earlier
#print axioms record
end Front
