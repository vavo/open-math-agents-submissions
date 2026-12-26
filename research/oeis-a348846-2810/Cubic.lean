import Tail

namespace OMA.R_oeis_a348846_R2
open OMA.S_oeis_a348846

def checkColumn (p : ℕ) : Bool :=
  (List.range (cutoff p)).all fun n =>
    if p^3 < n ∧ greatestPrimeFactor n = p then
      !(solveBits (fun _ => false) ((n-1)/(p*p)+1) n)
    else true

theorem column_test {p : ℕ} (hp : p.Prime) (ho : p%2=1) :
    checkColumn p = true ↔ ∀ n ∈ fixedPoints p, n ≤ p^3 := by
  rw [checkColumn,List.all_eq_true]
  constructor
  · intro h n hn
    by_contra! above
    have lt : n < cutoff p := Nat.lt_of_not_le fun e => no_fixed_above_cutoff hp ho e hn
    have c := h n (List.mem_range.mpr lt)
    have hb := hp.two_le
    have hn' : 1 < n := by
      have h2 := Nat.pow_le_pow_left hb 3
      omega
    have val := (independent (fun _ => false) _ hp ho hn' hn.2 (Nat.lt_succ_self _)).mpr hn.1
    rw [if_pos ⟨above,hn.2⟩,val] at c
    exact Bool.noConfusion c
  · intro h n _
    split
    · rename_i hit
      have h2 := Nat.pow_le_pow_left hp.two_le 3
      have hn' : 1 < n := by omega
      have val := independent (fun _ => false) _ hp ho hn' hit.2
        (Nat.lt_succ_self ((n-1)/(p*p)))
      have falseBit := mt val.mp (fun eq => Nat.not_le.mpr hit.1 (h n ⟨eq,hit.2⟩))
      simpa using falseBit
    · rfl

theorem cubic_iff :
    (∀ p : ℕ, p.Prime → Odd p → (fixedPoints p).Finite ∧
      ∃ m : ℕ, IsGreatest (fixedPoints p) m ∧ p^2 < m ∧ m ≤ p^3) ↔
    ∀ p : ℕ, p.Prime → Odd p → checkColumn p = true := by
  constructor
  · intro h p hp odd
    obtain ⟨_,m,hm,_,bound⟩ := h p hp odd
    exact (column_test hp (Nat.odd_iff.mp odd)).mpr fun _ hn => (hm.2 hn).trans bound
  · intro h p hp odd
    have ho := Nat.odd_iff.mp odd
    have upper := (column_test hp ho).mp (h p hp odd)
    obtain ⟨member, above⟩ := (sharp_lower_witness hp ho).1
    have subset : fixedPoints p ⊆ Set.Iic (p^3) := fun n hn => upper n hn
    have finite := (Set.finite_Iic (p^3)).subset subset
    obtain ⟨m,greatest⟩ := (show BddAbove (fixedPoints p) from ⟨p^3,subset⟩).exists_isGreatest_of_nonempty ⟨_,member⟩
    exact ⟨finite,m,greatest,above.trans_le (greatest.2 member),upper m greatest.1⟩

#print axioms cubic_iff
end OMA.R_oeis_a348846_R2
