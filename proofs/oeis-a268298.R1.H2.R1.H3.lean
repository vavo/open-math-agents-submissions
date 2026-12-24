import OMAReductions.R_oeis_a268298_R1_H2_R1

-- Credit: @vavo

open Finset OMA.R_oeis_a268298_R1_H2_R1

private lemma rowDvd {n k d : ℕ} (hn : d ∣ n) (hc : d.Coprime k) :
    d ∣ n.choose k := by
  apply hc.dvd_of_dvd_mul_right
  cases k with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hn _

private lemma sumDvd {s : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact dvd_add (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H3 := by
  intro p B r m hp hb hB hbp hr hm
  have pp := hp.pos
  have po := hp.odd_of_ne_two (by omega)
  have mem : m ∈ Icc 1 r := mem_Icc.mpr ⟨by omega,by omega⟩
  have zero (i : ℕ) (hi : i ≤ r-i) : (p^i).choose (B*p^(r-i)-1) = 0 := by
    have hl := Nat.pow_le_pow_right pp hi
    have ht : 0 < p^(r-i) := Nat.pow_pos pp
    have ha : p^i+2 ≤ B*p^(r-i) := by nlinarith [Nat.mul_le_mul_right (p^(r-i)) hB]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have lead : (p^m).choose (B*p^(r-m)-1) ≡ (if r%2=1 then p^m else 0) [MOD p^(m+1)] := by
    split
    · have ht : 0 < p^(r-m) := Nat.pow_pos pp
      apply leading p m _ _ hp (dvd_refl _) (hb.mul po.pow)
      · nlinarith
      · conv => rhs; rw [show m = r-m+1 by omega, pow_succ]
        exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hbp.le)
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · rw [zero m (by omega)]
  rw [← add_sum_erase _ _ mem]
  have rest : p^(m+1) ∣ ∑ i ∈ (Icc 1 r).erase m, (p^i).choose (B*p^(r-i)-1) := by
    apply sumDvd
    intro i hi
    obtain ⟨ne,hi'⟩ := mem_erase.mp hi
    obtain ⟨il,iu⟩ := mem_Icc.mp hi'
    by_cases h : i < m
    · rw [zero i (by omega)]
      exact dvd_zero _
    apply rowDvd (pow_dvd_pow p (by omega))
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    by_cases e : i = r
    · rw [e, Nat.sub_self, pow_zero, mul_one] at hd
      have := Nat.le_of_dvd (by omega : 0 < B-1) hd
      omega
    have ht : 0 < p^(r-i) := Nat.pow_pos pp
    have hb' : 1 ≤ B*p^(r-i) := by nlinarith
    have hd' : p ∣ B*p^(r-i) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have := Nat.dvd_sub hd' hd
    rw [show B*p^(r-i)-(B*p^(r-i)-1) = 1 by omega] at this
    exact hp.not_dvd_one this
  simpa only [add_zero] using lead.add (Nat.modEq_zero_iff_dvd.mpr rest)
